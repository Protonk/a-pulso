import APulso.HistoryReserve
import APulso.HistoryInventory
import APulso.HistoryTransfer
import APulso.TallyStripHit

/-! An output above its later allowance has an earlier receipt on the
recorded motion. From the last hit onward, charge all input failures
and k further omissions against the original rate of growth. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open TerminalRows Set Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {V B : Lattice → ℝ} {s b₀ T l A ε τ z : ℝ} {k : ℕ} {i : Lattice}

/-- Spend the heat term on the force, the two input slots together
and the additional finite deletion. -/
private theorem earlier_young {N : ℝ} (hn : 0 < N) (hl : 0 < l) (ha : 1 ≤ A)
    (x f c d : ℝ) :
    -2*N^2*x^2 + 2*x*f + (4*A*N*x*c + 2*x*d)/l ≤
      A^2 * (2*(f^2/N^2) + 6/l^2*c^2 + 2/(l^2*N^2)*d^2) := by
  have one := one_le_pow₀ (n := 2) ha
  calc
    _ = -2*(N*x)^2 + 2*(N*x)*(f/N + 2*A*c/l + d/(l*N)) := by field_simp; ring
    _ ≤ 2*(f/N)^2 + (2*A*c/l)^2 + 2*(d/(l*N))^2 := by
      linarith only [sq_nonneg (N*x - 2*(f/N)),sq_nonneg (N*x - 2*A*c/l),
        sq_nonneg (N*x - 2*(d/(l*N)))]
    _ = 2*(f^2/N^2) + A^2*(4/l^2*c^2) + 2/(l^2*N^2)*d^2 := by
      rw [div_pow,div_pow,div_pow,mul_pow l]
      ring
    _ ≤ _ := by
      rw [mul_add (A^2),mul_add (A^2)]
      exact add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) one)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg l)) (sq_nonneg _)) (sq_nonneg _)))
        (le_mul_of_one_le_left (by positivity) one)

/-- Keep the sign when a row loses energy or when the cost of the
omissions exceeds its work. The same rate is used at every deadline. -/
def earlierSigned (u g : ℝ → State) (V : Lattice → ℝ) (A l : ℝ)
    (k : ℕ) (i : Lattice) (w : ℝ) :=
  min (rowRate u g w i) (LineWork.work (u w) i - inputCost V A k (u w) i/l)

/-- Record both the positive contributions and the balance remaining
after all declines have been paid for on the same interval. -/
def EarlierPayment (u g : ℝ → State) (V : Lattice → ℝ) (A l ε : ℝ)
    (k : ℕ) (i : Lattice) (τ z : ℝ) : Prop :=
  (1-ε)*‖(u z).val i‖^2 < (∫ w in τ..z, max (earlierSigned u g V A l k i w) 0) ∧
  (1-ε)*‖(u z).val i‖^2 < (∫ w in τ..z, earlierSigned u g V A l k i w)

private theorem earlier_charge (u g : ℝ → State) (V : Lattice → ℝ)
    (ha : 1 ≤ A) (hl : 0 < l) (hi : 0 < length i) (k : ℕ) (w : ℝ) :
    rowRate u g w i ≤ earlierSigned u g V A l k i w +
      A^2 * (2*(‖(g w).val i‖^2 / length i^2) + 6/l^2 * mixCost V (u w) i^2 +
        2*k/(l^2 * length i^2) * Brocot.inputSquares (u w) i) := by
  have nn := Brocot.inputSquares_nn (u w) i
  rw [← sub_le_iff_le_add]
  refine le_min (sub_le_self _ (by positivity)) ?_
  have heat := earlier_young hi hl ha ‖(u w).val i‖ ‖(g w).val i‖ (mixCost V (u w) i)
    (Real.sqrt (k * Brocot.inputSquares (u w) i))
  rw [Real.sq_sqrt (by positivity)] at heat
  rw [rowRate_eq,inputCost,show 2*(k:ℝ)/(l^2 * length i^2) = 2/(l^2 * length i^2)*k by ring,
    mul_assoc (2/(l^2 * length i^2))]
  have force := (le_abs_self _).trans (abs_real_inner_le_norm ((u w).val i) ((g w).val i))
  linarith only [heat,force]

theorem earlierSigned_cont (run : Run u g s T) (hv : Allowance V)
    (st : s ≤ τ) (tz : τ ≤ z) (zt : z < T) (A l : ℝ) (k : ℕ) (i : Lattice) :
    ContinuousOn (earlierSigned u g V A l k i) (Icc τ z) := by
  have hz : z ∈ Ico s T := ⟨st.trans tz,zt⟩
  have arc := run.arc z hz
  have work : ContinuousOn (fun q => LineWork.work (u q) i) (Icc s z) :=
    ((OutputMass.row_cont arc.regular i).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont arc i)).const_mul 2
  have paid := work.sub ((inputCost_cont run hz hv A k i).div_const l)
  have rate := rowRate_cont run st tz zt i
  exact rate.inf (paid.mono (Icc_subset_Icc_left st))

theorem earlierSigned_integrable (run : Run u g s T) (hv : Allowance V)
    (st : s ≤ τ) (tz : τ ≤ z) (zt : z < T) (A l : ℝ) (k : ℕ) (i : Lattice) :
    IntervalIntegrable (earlierSigned u g V A l k i) volume τ z :=
  (earlierSigned_cont run hv st tz zt A l k i).intervalIntegrable_of_Icc tz

private theorem earlier_bill {R b : ℝ} (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (hv : Allowance V) (ha : 1 ≤ A) (hl : 0 < l) (ne : i ≠ 0) (k : ℕ)
    (cap : ‖(u b₀).val i‖^2 + (∫ w in s..T, ‖(g w).val i‖^2 / length i^2) ≤ R^2)
    (bt : b₀ ≤ τ) (tz : τ ≤ z) (zt : z < T) (zb : z ≤ b) (be : b ≤ T)
    (hit : ‖(u τ).val i‖ = A * R) :
    ‖(u z).val i‖^2 ≤ (∫ w in τ..z, earlierSigned u g V A l k i w) +
      A^2 * (3 * R^2 + 6/l^2 * (∫ w in b₀..b, mixCost V (u w) i^2) +
        2*k/(l^2 * length i^2) * (∫ w in b₀..T, Brocot.inputSquares (u w) i)) := by
  have hi := zero_lt_one.trans_le (frequency_gap ne)
  have st := hb.1.trans bt
  have sub : uIcc τ z ⊆ uIcc b₀ T := by
    rw [uIcc_of_le tz,uIcc_of_le hb.2.le]
    exact Icc_subset_Icc bt zt.le
  have fg : IntervalIntegrable (fun w => ‖(g w).val i‖^2 / length i^2) volume s T :=
    (((OutputMass.row_cont run.force3 i).norm.pow 2).div_const _).intervalIntegrable_of_Icc run.lt.le
  have f := fg.mono_set (sub.trans (by
    rw [uIcc_of_le hb.2.le,uIcc_of_le run.lt.le]
    exact Icc_subset_Icc_left hb.1))
  have mix := (hv.mix_integrals run hb).1 i ne
  have inp := inputSquares_integrable run hb i
  have sub' : uIcc b₀ b ⊆ uIcc b₀ T := by
    rw [uIcc_of_le (bt.trans (tz.trans zb)),uIcc_of_le hb.2.le]
    exact Icc_subset_Icc_right be
  have m := mix.mono_set sub
  have d := inp.mono_set sub
  have rate := earlierSigned_integrable run hv st tz zt A l k i
  let M := 6/l^2
  let D := 2*k/(l^2 * length i^2)
  have cost := ((f.const_mul 2).add (m.const_mul M)).add (d.const_mul D)
  have due := intervalIntegral.integral_mono_on tz
    ((rowRate_cont run st tz zt i).intervalIntegrable_of_Icc tz)
    (rate.add (cost.const_mul (A^2))) (fun q _ => earlier_charge u g V ha hl hi k q)
  rw [rowRate_integral run st tz zt i,hit,mul_pow,
    intervalIntegral.integral_add rate (cost.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((f.const_mul 2).add (m.const_mul M)) (d.const_mul D),
    intervalIntegral.integral_add (f.const_mul 2) (m.const_mul M),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at due
  have fs := (intervalIntegral.integral_mono_interval st tz zt.le
    (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) fg).trans
    ((le_add_of_nonneg_left (sq_nonneg _)).trans cap)
  have ms := intervalIntegral.integral_mono_interval bt tz zb
    (Eventually.of_forall fun _ => sq_nonneg _) (mix.mono_set sub')
  have ds := intervalIntegral.integral_mono_interval bt tz zt.le
    (Eventually.of_forall fun _ => Brocot.inputSquares_nn ..) inp
  have up := add_le_add (add_le_add (mul_le_mul_of_nonneg_left fs zero_le_two)
    (mul_le_mul_of_nonneg_left ms (show 0 ≤ M by unfold M; positivity)))
    (mul_le_mul_of_nonneg_left ds (show 0 ≤ D by unfold D; positivity))
  change _ ≤ _ + A^2 * (3 * R^2 + M * _ + D * _)
  linarith only [due,mul_le_mul_of_nonneg_left up (sq_nonneg A)]

private theorem earlier_point (tz : τ < z) (hl : 0 < l)
    (int : IntervalIntegrable (earlierSigned u g V A l k i) volume τ z)
    (pos : 0 < ∫ w in τ..z, earlierSigned u g V A l k i w) :
    ∃ w ∈ Ioo τ z, 0 < rowRate u g w i ∧
      inputCost V A k (u w) i < l * LineWork.work (u w) i := by
  by_contra none
  have zero (w) (hw : w ∈ Ioo τ z) : earlierSigned u g V A l k i w ≤ 0 := by
    refine le_of_not_gt fun high => ?_
    obtain ⟨up,paid⟩ := lt_min_iff.mp high
    exact none ⟨w,hw,up,(div_lt_iff₀' hl).mp (sub_pos.mp paid)⟩
  have cap := intervalIntegral.integral_mono_on_of_le_Ioo tz.le int
    (intervalIntegrable_const (c := (0:ℝ))) zero
  exact pos.not_ge (by simpa using cap)

/-- A one-derivative allowance is enough if it covers the starting
square and force at this key and the total bill is small enough. -/
theorem earlier_receipt_on {R b : ℝ} (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (hv : Allowance V) (ha : 1 ≤ A) (hl : 0 < l) (small : ε < 1)
    (larger : V i ≤ R) (ne : i ≠ 0) (zb : z ≤ b) (be : b ≤ T)
    (cap : ‖(u b₀).val i‖^2 + (∫ w in s..T, ‖(g w).val i‖^2 / length i^2) ≤ R^2)
    (hz : z ∈ Ioo b₀ T)
    (pay : A^2 * (3 * R^2 + 6/l^2 * (∫ w in b₀..b, mixCost V (u w) i^2) +
      2*k/(l^2 * length i^2) * (∫ w in b₀..T, Brocot.inputSquares (u w) i)) <
        ε*‖(u z).val i‖^2) :
    ∃ τ ∈ Ico b₀ z, (∀ w ∈ Ioc τ z, Above V A (u w) i) ∧
      EarlierPayment u g V A l ε k i τ z ∧
      ∃ w ∈ Ioo τ z, 0 < rowRate u g w i ∧
        inputCost V A k (u w) i < l * LineWork.work (u w) i := by
  have an := zero_le_one.trans ha
  have mn := intervalIntegral.integral_nonneg (hz.1.le.trans zb) (μ := volume)
    (f := fun w => mixCost V (u w) i^2) (fun _ _ => sq_nonneg _)
  have dn := intervalIntegral.integral_nonneg hb.2.le (μ := volume)
    (f := fun w => Brocot.inputSquares (u w) i) (fun _ _ => Brocot.inputSquares_nn ..)
  have rn := (hv.nn i).trans larger
  have finish : A*R < ‖(u z).val i‖ := by
    apply (sq_lt_sq₀ (mul_nonneg an rn) (norm_nonneg _)).mp
    rw [mul_pow]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg A))
      (pay.trans_le (mul_le_of_le_one_left (sq_nonneg _) small.le))
    exact ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 3)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have start : ‖(u b₀).val i‖ ≤ A*R := by
    have nn := intervalIntegral.integral_nonneg run.lt.le (μ := volume)
      (f := fun w => ‖(g w).val i‖^2 / length i^2) (fun _ _ => by positivity)
    exact ((sq_le_sq₀ (norm_nonneg _) rn).mp
      ((le_add_of_nonneg_right nn).trans cap)).trans (le_mul_of_one_le_left rn ha)
  have arc := run.arc z ⟨hb.1.trans hz.1.le,hz.2⟩
  have cont := (OutputMass.row_cont arc.regular i).norm.mono (Icc_subset_Icc_left hb.1)
  obtain ⟨τ,bt,tz,hit,high⟩ := strip_last hz.1.le cont start finish
  have core := earlier_bill run hb hv ha hl ne k cap bt tz.le hz.2 zb be hit
  have big : (1-ε)*‖(u z).val i‖^2 < ∫ w in τ..z, earlierSigned u g V A l k i w := by
    linarith only [core,pay]
  have cont := earlierSigned_cont run hv (hb.1.trans bt) tz.le hz.2 A l k i
  have int := cont.intervalIntegrable_of_Icc tz.le (μ := volume)
  have paid : EarlierPayment u g V A l ε k i τ z :=
    ⟨big.trans_le (intervalIntegral.integral_mono_on tz.le int
      ((cont.sup continuousOn_const).intervalIntegrable_of_Icc tz.le) (fun _ _ => le_max_left ..)),big⟩
  refine ⟨τ,⟨bt,tz⟩,?_,paid,earlier_point tz hl int
    (lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr small.le) (sq_nonneg _)) big)⟩
  intro w hw
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left larger an)
  rcases hw.2.eq_or_lt with rfl|lt
  · exact finish
  exact high w ⟨hw.1,lt⟩

theorem earlier_receipt_of_bill (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (hv : Allowance V) (ha : 1 ≤ A) (hl : 0 < l) (small : ε < 1)
    (cap : ‖(u b₀).val i‖^2 + (∫ w in s..T, ‖(g w).val i‖^2 / length i^2) ≤ V i^2)
    (hz : z ∈ Ioo b₀ T)
    (pay : A^2 * (3 * V i^2 + 6/l^2 * (∫ w in b₀..T, mixCost V (u w) i^2) +
      2*k/(l^2 * length i^2) * (∫ w in b₀..T, Brocot.inputSquares (u w) i)) <
        ε*‖(u z).val i‖^2) :
    ∃ τ ∈ Ico b₀ z, (∀ w ∈ Ioc τ z, Above V A (u w) i) ∧
      EarlierPayment u g V A l ε k i τ z ∧
      ∃ w ∈ Ioo τ z, 0 < rowRate u g w i ∧
        inputCost V A k (u w) i < l * LineWork.work (u w) i := by
  have ne : i ≠ 0 := by
    rintro rfl
    have d := intervalIntegral.integral_nonneg hb.2.le (μ := volume)
      (f := fun w => mixCost V (u w) 0^2) (fun _ _ => sq_nonneg _)
    simp only [(u z).property.1.1,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
      show length 0 = 0 by simp [length,vector],div_zero,zero_mul] at pay
    exact pay.not_ge (by positivity)
  exact earlier_receipt_on run hb hv ha hl small le_rfl ne hz.2.le le_rfl cap hz pay

/-- Each key exceeding its later allowance has its own last crossing.
The earlier receipt pays for all but an ε fraction of the final square,
even with a charge of 1/l times the possible erased work. -/
theorem earlier_receipt (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (hv : Inventory u g s b₀ T V) (hB : Allowance B) (ha : 1 ≤ A)
    (hl : 0 < l) (he : 0 < ε) (small : ε < 1)
    (pay : ∀ i ≠ 0,
      3 * V i^2 + 6/l^2 * (∫ w in b₀..T, mixCost V (u w) i^2) +
      2*k/(l^2 * length i^2) * (∫ w in b₀..T, Brocot.inputSquares (u w) i) ≤ ε * B i^2)
    (hz : z ∈ Ioo b₀ T) (above : Above B A (u z) i) :
    ∃ τ ∈ Ico b₀ z, (∀ w ∈ Ioc τ z, Above V A (u w) i) ∧
      EarlierPayment u g V A l ε k i τ z ∧
      ∃ w ∈ Ioo τ z, 0 < rowRate u g w i ∧
        inputCost V A k (u w) i < l * LineWork.work (u w) i := by
  have ne : i ≠ 0 := by
    rintro rfl
    simp [Above,hB.zero,(u z).property.1.1] at above
  refine earlier_receipt_of_bill run hb hv.toAllowance ha hl small
    (hv.covers i b₀ (right_mem_Icc.mpr hb.1)) hz ?_
  have gap := mul_lt_mul_of_pos_left
    ((sq_lt_sq₀ (mul_nonneg (zero_le_one.trans ha) (hB.nn i)) (norm_nonneg _)).mpr above) he
  rw [mul_pow] at gap
  exact (mul_le_mul_of_nonneg_left (pay i ne) (sq_nonneg A)).trans_lt
    ((mul_left_comm _ _ _).trans_lt gap)

/-- On any key passing the old tests, the strict cost guard gives
both receipt and an order surviving each permitted deletion. -/
theorem earlier_order_of_gain (hv : Allowance V) {w : ℝ}
    (old : ∀ t ∈ Icc s b₀, 0 < gain u t w i ∧ 0 < ‖(u w).val i‖^2 - ‖(u t).val i‖^2)
    (ha : 1 ≤ A) (hl : 0 < l) (limit : l ≤ 1)
    (above : Above V A (u w) i) (up : 0 < rowRate u g w i)
    (paid : inputCost V A k (u w) i < l * LineWork.work (u w) i) :
    (∀ t ∈ Icc s b₀, 0 < receiving u g t w i) ∧
      ∀ S : Finset Lattice, S.card ≤ k → 0 < keptWork V A (u w) S i ∧
        ∃ p, Present V A (u w) p i ∧ p ∉ S ∧ 0 < edge (u w) p i := by
  have nn := inputCost_nn hv ha k (u w) i
  have inc := pos_of_mul_pos_right (nn.trans_lt paid) hl.le
  constructor
  · intro t ht
    exact (receiving_pos ..).mpr ⟨(old t ht).1,sub_pos.mp (old t ht).2,inc,up⟩
  intro S size
  have bound := (le_abs_self _).trans (keptWork_le_input hv ha size above)
  have kept : 0 < keptWork V A (u w) S i := by
    linarith only [bound,paid,mul_le_of_le_one_left inc.le limit]
  exact ⟨kept,keptWork_pos kept⟩

/-- At a contributing interior date the recorded motion passes the
receiving test from every old start. Even after choosing the finite
list at this date, some remaining order has positive sign. -/
theorem Inventory.earlier_order (hv : Inventory u g s b₀ T V) (run : Run u g s T)
    {w : ℝ} (hw : w ∈ Ioo b₀ T) (ha : 1 ≤ A) (hl : 0 < l) (limit : l ≤ 1)
    (above : Above V A (u w) i) (up : 0 < rowRate u g w i)
    (paid : inputCost V A k (u w) i < l * LineWork.work (u w) i) :
    (∀ t ∈ Icc s b₀, 0 < receiving u g t w i) ∧
      ∀ S : Finset Lattice, S.card ≤ k → 0 < keptWork V A (u w) S i ∧
        ∃ p, Present V A (u w) p i ∧ p ∉ S ∧ 0 < edge (u w) p i :=
  earlier_order_of_gain hv.toAllowance (fun _ ht => (hv.old run hw ha above ht).2)
    ha hl limit above up paid

end
end APulso.CutFlow
