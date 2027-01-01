import APulso.TradePrior
import APulso.TradeCharge
import APulso.TradeSuffix

/-! Look behind a delivery to the company. Once a supplier clears
the allowance, its opening energy is covered by earlier receipts
from outside the company. Later receipts enter on a disjoint interval. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.GlobalControl Toromi.PeriodicStability TerminalRows Set MeasureTheory Filter
noncomputable section

variable {u g : ℝ → State} {s T b₀ t y A ε l : ℝ} {k : ℕ}
    {V C : Lattice → ℝ} {F : Finset Lattice} {p : Lattice}

/-- Young's inequality charges the prescribed force on the rest of
the interval to the inventory. The entire charge is at most 1/A²
of the row energy at the date the test is made. -/
private theorem active_loss (top : Orders u g s b₀ T V C A l ε k)
    (st : s ≤ t) (ty : t ≤ y) (yt : y < T) (hit : Above C A (u t) p) :
    (∫ q in t..y, out (u q) {p}) ≤ (1+1/A^2)*‖(u t).val p‖^2 := by
  have ac := top.factor
  have ap := zero_lt_one.trans_le ac
  rcases ty.eq_or_lt with eq|lt
  · subst y
    rw [intervalIntegral.integral_same]
    positivity
  have ne : p ≠ 0 := by
    rintro rfl
    simp [Above,top.allowance.zero,(u t).property.1.1] at hit
  have lp := zero_lt_one.trans_le (frequency_gap ne)
  have past := attained_prefix top.run ⟨st.trans_lt lt,yt⟩
  have row := signed_gain_row past ⟨st,lt⟩ p (sq_nonneg _) le_rfl
  have heat := intervalIntegral.integral_nonneg (μ := volume) (f := fun q =>
    length p ^ 2 * profile 1 (u q).val p ^ 2) ty
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have force := intervalIntegral.integral_mono_interval st ty yt.le
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((OutputMass.row_cont top.run.force3 p).norm.pow 2).intervalIntegrable_of_Icc
      (μ := volume) top.run.lt.le)
  have old := top.inventory.covers p s (left_mem_Icc.mpr top.cutoff.1)
  rw [intervalIntegral.integral_div] at old
  have cap := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sq_nonneg _)).trans old) (sq_nonneg (length p))
  rw [mul_div_cancel₀ _ (sq_pos_of_pos lp).ne'] at cap
  have loss : (∫ q in t..y, out (u q) {p}) ≤ ‖(u t).val p‖^2 + V p^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos lp)
    have nn := mul_nonneg (sq_nonneg (length p)) (sq_nonneg ‖trace u y p‖)
    linarith only [row,heat,force,cap,nn]
  have high := top.above hit
  have bound := pow_le_pow_left₀ (mul_nonneg ap.le (top.inventory.nn p)) high.le 2
  rw [mul_pow] at bound
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  exact loss.trans (add_le_add le_rfl ((le_div_iff₀' (sq_pos_of_pos ap)).mpr bound))

namespace Trade

def price (A ε : ℝ) := (1+1/A^2)/(1-ε)

theorem price_gt_one (ha : 1 ≤ A) (he : ε ∈ Ioo (0:ℝ) 1) : 1 < price A ε := by
  have ap := zero_lt_one.trans_le ha
  rw [price,lt_div_iff₀ (sub_pos.mpr he.2),one_mul]
  exact (sub_lt_self _ he.1).trans_le (le_add_of_nonneg_right (by positivity))

theorem price_lower (ha : 1 ≤ A) (he : ε ∈ Ioo (0:ℝ) 1) : 1 ≤ price A ε :=
  (price_gt_one ha he).le

/-- Charge the energy at t before t. From t to the end of the
trade interval, the row can also use new work from other outsiders. -/
theorem active_suffix (top : Orders u g s b₀ T V C A l ε k)
    (bt : b₀ < t) (ty : t ≤ y) (yt : y < T)
    (hit : Above C A (u t) p) (off : p ∉ F) (size : l^2 * (F.card : ℝ) ≤ k) :
    (∫ q in t..y, exteriorWork (u q) F 1 p) ≤
      price A ε * ∫ q in b₀..y, outsideIn (u q) F p := by
  have run := top.run
  have order := top.earlier ⟨bt,ty.trans_lt yt⟩ hit
  have st := top.cutoff.1.trans bt.le
  have paid := order.outsideIn_scaled run top.cutoff (ty.trans_lt yt) top.inventory.toAllowance
    top.factor top.fraction top.accuracy off size
  have early := (outsideIn_cont run top.cutoff.1 bt.le (ty.trans_lt yt) F p).intervalIntegrable_of_Icc
    (μ := volume) bt.le
  have late := (outsideIn_cont run st ty yt F p).intervalIntegrable_of_Icc (μ := volume) ty
  have pos := price_lower top.factor top.accuracy
  have cover := mul_le_mul_of_nonneg_left paid (zero_le_one.trans pos)
  rw [← mul_assoc,show price A ε * (1-ε) = 1+1/A^2 from
    div_mul_cancel₀ _ (sub_pos.mpr top.accuracy.2).ne'] at cover
  have debt := (active_loss top st ty yt hit).trans cover
  have outi : IntervalIntegrable (fun q => out (u q) {p}) volume t y := by
    have cs := (shares_continuous run st ty yt {p} (-1)).1
    simpa only [signedCut,neg_one_mul,out] using cs.intervalIntegrable_of_Icc (μ := volume) ty
  have step := intervalIntegral.integral_mono_on ty
    ((exteriorWork_cont run st ty yt F 1 p).intervalIntegrable_of_Icc ty)
    (outi.add late) (fun q _ => by
      simp only [out,Finset.sum_singleton,outsideIn]
      linarith only [le_max_left (LineWork.work (u q) p + exteriorWork (u q) F 1 p) (0:ℝ)])
  have nn := intervalIntegral.integral_nonneg (μ := volume) (f := fun q => outsideIn (u q) F p)
    ty (fun _ _ => outsideIn_nn ..)
  rw [intervalIntegral.integral_add outi late] at step
  rw [← intervalIntegral.integral_add_adjacent_intervals early late,mul_add]
  exact step.trans (add_le_add debt (le_mul_of_one_le_left nn pos))

variable (I : Trade u s T F 1)

/-- Earlier receipts from outside F, credited only through the end of I.
Use the same denominator as for deliveries to the company. -/
def prior (b₀ : ℝ) (p : Lattice) :=
  if p ∈ F then 0 else (∫ q in b₀..I.b, outsideIn (u q) F p) / I.total

theorem prior_nn (start : b₀ ≤ I.a) (p : Lattice) : 0 ≤ I.prior b₀ p := by
  unfold prior
  split
  · exact le_rfl
  exact div_nonneg (intervalIntegral.integral_nonneg (start.trans I.span.le)
    (fun _ _ => outsideIn_nn ..)) I.pos.le

/-- Every deadline in I uses outside receipts only through that
deadline. The single charge on the right suffices for all prefixes. -/
theorem supply_prefix (top : Orders u g s b₀ T V C A l ε k)
    (start : b₀ < I.a) (size : l^2 * (F.card : ℝ) ≤ k) (off : p ∉ F)
    (z : ℝ) (hz : z ∈ Icc I.a I.b) :
    (∫ q in I.a..z, exteriorWork (u q) F 1 p) ≤
      price A ε * (∫ q in b₀..z, outsideIn (u q) F p) +
        ∫ q in I.a..I.b, idleCharge C A F (u q) p := by
  have hc := top.allowance
  have ha := top.factor
  have pp := zero_le_one.trans (price_lower ha top.accuracy)
  have idle (q) := idleCharge_nn hc ha F (u q) p
  have old := intervalIntegral.integral_nonneg (μ := volume) (f := fun q => outsideIn (u q) F p)
    (start.le.trans hz.1) (fun _ _ => outsideIn_nn ..)
  have cont := idleCharge_cont top.run I.start I.span.le I.stop C A F p
  have rest := intervalIntegral.integral_mono_interval le_rfl hz.1 hz.2
    (Eventually.of_forall idle) (cont.intervalIntegrable_of_Icc (μ := volume) I.span.le)
  refine le_trans ?_ (add_le_add le_rfl rest)
  refine suffix_bound hz.1 ((I.continuous top.run p).mono (Icc_subset_Icc_right hz.2))
    (cont.mono (Icc_subset_Icc_right hz.2)) (fun q _ => idle q) (mul_nonneg pp old) ?_
  intro t ht high
  have hit : Above C A (u t) p := by
    by_contra h
    exact high.not_ge (exterior_le_idleCharge hc ha F h)
  exact active_suffix top (start.trans_le ht.1) ht.2 (hz.2.trans_lt I.stop) hit off size

theorem supply_bound (top : Orders u g s b₀ T V C A l ε k)
    (start : b₀ < I.a) (size : l^2 * (F.card : ℝ) ≤ k) (p : Lattice) :
    I.net p ≤ price A ε * I.prior b₀ p + I.read (fun v => idleCharge C A F v p) := by
  by_cases hp : p ∈ F
  · rw [I.net_inside hp,prior,if_pos hp,mul_zero,zero_add]
    exact div_nonneg (intervalIntegral.integral_nonneg I.span.le fun q _ =>
      idleCharge_nn top.allowance top.factor F (u q) p) I.pos.le
  rw [prior,if_neg hp,net,read,read,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (I.supply_prefix top start size hp _ (right_mem_Icc.mpr I.span.le)) I.pos.le

end Trade
end
end APulso.CutFlow
