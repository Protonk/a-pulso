import APulso.TallyRows
import APulso.TallyClock
import APulso.TallyError

/-! Retain positive losses in a finite range of frequencies. Three
cuts each cost at most a quarter of the guaranteed loss. The lower
cutoff accounts for any fixed forbidden set. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s r a₀ t b T L C κ K R σ : ℝ}

theorem retain_rows (F : Finset Lattice) (q : Lattice → ℝ) (P : Lattice → Prop)
    (d : ℝ) (cheap : ∀ G ⊆ F, (∀ p ∈ G, ¬ P p) → (∑ p ∈ G, q p) ≤ d) :
    ∃ G ⊆ F, (∀ p ∈ G, P p) ∧ (∑ p ∈ F, q p) ≤ (∑ p ∈ G, q p) + d := by
  classical
  refine ⟨F.filter P,Finset.filter_subset ..,fun p hp => (Finset.mem_filter.mp hp).2,?_⟩
  exact (Finset.sum_filter_add_sum_filter_not F P q).symm.le.trans
    (add_le_add le_rfl (cheap _ (Finset.filter_subset ..) fun _ hp => (Finset.mem_filter.mp hp).2))

/-- Integrate the absolute work of the whole finite selection. -/
theorem losses_le_work (run : Run u g s T) (st : s ≤ t) (tb : t < b) (bt : b < T)
    (F : Finset Lattice) {M : ℝ}
    (work : ∀ y ∈ Icc t b, (∑ p ∈ F, |LineWork.work (u y) p|) ≤ M) :
    (∑ p ∈ F, loss u t b p) ≤ M*(b-t) := by
  let f (p : Lattice) (y : ℝ) := |out (u y) {p}|
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume t b :=
    (integrable (attained_prefix run ⟨st.trans_lt tb,bt⟩) ⟨st,tb⟩ {p}).abs
  have total : IntervalIntegrable (fun y => ∑ p ∈ F, f p y) volume t b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have cap := intervalIntegral.integral_mono_on tb.le total
    (intervalIntegrable_const (c := M)) (fun y hy => by
      simpa only [f,out,Finset.sum_singleton,abs_neg] using work y hy)
  rw [intervalIntegral.integral_finsetSum each,intervalIntegral.integral_const,smul_eq_mul,
    mul_comm (b-t)] at cap
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) cap
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans
    (intervalIntegral.abs_integral_le_integral_abs tb.le)

/-- Only rows already known to have loss at most twice their starting
energy need the upper cutoff. -/
private theorem high_losses (rt : r ≤ t) (tb : t < b) (band : BandBounds u r b L C)
    (one : 1 ≤ K/√(b-t)) (large : 2*C ≤ K*(κ/4)) (F : Finset Lattice)
    (high : ∀ p ∈ F, K/√(b-t) ≤ length p)
    (cap : ∀ p ∈ F, loss u t b p/2 ≤ ‖(u t).val p‖^2) :
    (∑ p ∈ F, loss u t b p) ≤ κ/4*(L*√(b-t)) := by
  have dp := sqrt_pos.mpr (sub_pos.mpr tb)
  have lp := zero_le_one.trans band.scale
  have rp := zero_lt_one.trans_le one
  have price : (∑ p ∈ F, loss u t b p) ≤ 2 * ∑ p ∈ F, ‖(u t).val p‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => by linarith only [cap p hp]
  apply le_of_mul_le_mul_left _ rp
  rw [show K/√(b-t)*(κ/4*(L*√(b-t))) = K*(κ/4)*L by field_simp]
  linarith only [mul_le_mul_of_nonneg_left price rp.le,band.tail t ⟨rt,tb.le⟩ _ one F high,
    mul_le_mul_of_nonneg_right large lp]

/-- The cost of a row includes the energy at the two fixed dates and
all the absolute forcing work, even after the interval under study. -/
def selectionCost (u g : ℝ → State) (r a₀ T : ℝ) (p : Lattice) : ℝ :=
  ‖(u r).val p‖^2 + rowError u g r T p + ‖(u a₀).val p‖^2

theorem paid_row (run : Run u g s T) (hr : r ∈ Ico s T)
    (rt : r ≤ t) (tb : t < b) (bt : b < T) (sp : 0 < σ) (small : σ ≤ 1/4)
    {p : Lattice} (cheap : selectionCost u g r a₀ T p < σ/1000 * loss u t b p) :
    0 < loss u t b p ∧
    ‖(u r).val p‖^2 + rowError u g r T p ≤ σ/1000 * loss u t b p ∧
    loss u t b p/2 ≤ ‖(u t).val p‖^2 ∧ ‖(u a₀).val p‖^2 ≤ σ*‖(u t).val p‖^2/4 := by
  unfold selectionCost at cheap
  have nn := add_nonneg (sq_nonneg ‖(u r).val p‖) (rowError_nn u g hr.2.le p)
  have pos := (add_nonneg nn (sq_nonneg _)).trans_lt cheap
  have lost : 0 < loss u t b p := pos_of_mul_pos_right pos (by positivity)
  have tiny := (le_add_of_nonneg_right (sq_nonneg _)).trans cheap.le
  have cap := strip_loss_le run hr rt tb.le bt small lost tiny
  exact ⟨lost,tiny,cap,by linarith only [cheap,nn,pos,mul_le_mul_of_nonneg_left cap sp.le]⟩

/-- Separate the slope at the chosen earlier date from the fixed
cost of the opening at r and the force through T. -/
theorem selection_tail (run : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ B : ℝ, 0 < B ∧ ∀ a₀ R : ℝ, 1 ≤ R → ∀ F : Finset Lattice, (∀ p ∈ F, R ≤ length p) →
      R^2 * (∑ p ∈ F, selectionCost u g r a₀ T p) ≤ B + Brocot.slopeSize (u a₀) := by
  obtain ⟨D,dp,err⟩ := error_tail run hr
  refine ⟨Brocot.slopeSize (u r)+D,add_pos_of_nonneg_of_pos (sq_nonneg _) dp,?_⟩
  intro a₀ R one F high
  simp only [selectionCost,Finset.sum_add_distrib,mul_add]
  have cap (z) := high_energy_le_slope (u z) (zero_le_one.trans one) F high
  exact add_le_add (add_le_add (cap r) (err R one F high)) (cap a₀)

/-- With Q bounded, a short duration forces the lower cutoff
δ/(√L √(b-t)) above M. On those rows the combined earlier cost
is already small compared with Q. -/
private theorem late_cutoff (T : ℝ) {M D B η : ℝ} (mo : 1 ≤ M) (dp : 0 < D)
    (bp : 0 < B) (ep : 0 < η) (co : 1 ≤ C) (kp : 0 < κ) :
    ∃ z < T, ∀ t b L : ℝ, z < t → t < b → b < T → 1 ≤ L → κ*(L*√(b-t)) ≤ D →
    √(b-t) ≤ 1 ∧ ∃ R, M ≤ R ∧ (κ/4/C)^2 = L*(b-t)*R^2 ∧ C*L*√L*R*(b-t) ≤ κ/4*(L*√(b-t)) ∧
      B ≤ R^2 * (η * (κ/4*(L*√(b-t)))) := by
  have mp := zero_lt_one.trans_le mo
  have cp := zero_lt_one.trans_le co
  let δ := κ/4/C
  have pos : 0 < δ := by unfold δ; positivity
  let d := min 1 (min (κ * δ^2/(M^2*D)) (δ^2 * η * (κ/4)/B))
  have small : 0 < d := by unfold d; positivity
  refine ⟨T-d^2,sub_lt_self _ (by positivity),?_⟩
  intro t b L zt tb bt one cap
  have near : √(b-t) ≤ d := sqrt_le_iff.mpr ⟨small.le,by linarith only [zt,bt]⟩
  have lp := zero_lt_one.trans_le one
  have hp := sqrt_pos.mpr (sub_pos.mpr tb)
  let R := δ/(√L*√(b-t))
  have rp : 0 < R := by unfold R; positivity
  have eq : R*(√L*√(b-t)) = δ := div_mul_cancel₀ _ (by positivity)
  have sq : R^2 * (L*√(b-t)) * √(b-t) = δ^2 := by
    rw [← eq,mul_pow,mul_pow,sq_sqrt lp.le]
    ring
  obtain ⟨short,dim,fee⟩ := (show √(b-t) ≤ 1 ∧ √(b-t) ≤ κ*δ^2/(M^2*D) ∧
      √(b-t) ≤ δ^2*η*(κ/4)/B from by simpa only [d,le_min_iff] using near)
  have exactCut : (κ/4/C)^2 = L*(b-t)*R^2 := by
    rw [← sq]
    linear_combination R^2 * L * sq_sqrt (sub_nonneg.mpr tb.le)
  refine ⟨short,R,?_,exactCut,?_,?_⟩
  · have cost := (le_div_iff₀ (by positivity : 0 < M^2*D)).mp dim
    rw [← sq] at cost
    apply le_of_sq_le_sq _ rp.le
    apply le_of_mul_le_mul_right _ (show 0 < κ*(L*√(b-t))*√(b-t) by positivity)
    linarith only [cost,mul_le_mul_of_nonneg_left cap
      (show 0 ≤ M^2*√(b-t) by positivity)]
  · apply le_of_eq
    calc
      _ = C * (R*(√L*√(b-t))) * (L*√(b-t)) := by
        linear_combination -(C*L*√L*R) * sq_sqrt (sub_nonneg.mpr tb.le)
      _ = _ := by rw [eq,mul_div_cancel₀ _ cp.ne']
  have cost := (le_div_iff₀ bp).mp fee
  rw [← sq] at cost
  apply le_of_mul_le_mul_right _ hp
  linarith only [cost]

/-- Choose the upper frequency scale and strip width before the earlier
date and the forbidden names. The late threshold can depend on both.
All losses are computed at attained endpoints. -/
theorem selected_rows_range (run : Run u g s T) (hr : r ∈ Ico s T) {C κ : ℝ}
    (co : 1 ≤ C) (kp : 0 < κ) :
    ∃ K σ : ℝ, 1 ≤ K ∧ 0 < σ ∧ σ ≤ 1/4 ∧
      ∀ a₀ ∈ Ico r T, ∀ H : Finset Lattice, ∃ z < T, ∀ t b L : ℝ,
      z < t → a₀ < t → t < b → b < T → BandBounds u r b L C →
      κ*(L*√(b-t)) ≤ score u t b → ∃ F : Finset Lattice, Disjoint F H ∧
      (∀ p ∈ F, ReadyRow u g r a₀ t b T σ p) ∧
      (∀ p ∈ F, length p ^ 2 * (b-t) ≤ K^2) ∧
      (∀ p ∈ F, (κ/4/C)^2 ≤ L*(b-t)*length p^2) ∧
      κ/8*(L*√(b-t)) < ∑ p ∈ F, loss u t b p := by
  let K := max 1 (2*C/(κ/4))
  have ko : 1 ≤ K := le_max_left ..
  have large : 2*C ≤ K*(κ/4) := (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  let σ := exp (-2*K^2)/4
  have sp : 0 < σ := by unfold σ; positivity
  have small : σ ≤ 1/4 := div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (by linarith only [sq_nonneg K])) (by norm_num)
  have ep : 0 < σ/1000 := by positivity
  obtain ⟨D,dp,full⟩ := attained_score_bound run
  refine ⟨K,σ,ko,sp,small,?_⟩
  intro a₀ ha H
  obtain ⟨B,bp,tail⟩ := selection_tail run hr
  let M := 1 + ∑ p ∈ H, length p
  have mo : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨z,ztop,cutoff⟩ := late_cutoff T mo dp
    (add_pos_of_pos_of_nonneg bp (show 0 ≤ Brocot.slopeSize (u a₀) from sq_nonneg _)) ep co kp
  refine ⟨z,ztop,?_⟩
  intro t b L zt early tb bt band high
  have rt := ha.1.trans early.le
  have st := hr.1.trans rt
  obtain ⟨short,R,mr,exactCut,low,cost⟩ := cutoff t b L zt tb bt band.scale
    (high.trans (full t b st tb bt))
  have one := mo.trans mr
  have dp' := sqrt_pos.mpr (sub_pos.mpr tb)
  have lp := zero_lt_one.trans_le band.scale
  let Q := L*√(b-t)
  have qp : 0 < Q := mul_pos lp dp'
  have near : 7*κ/8*Q < score u t b := by
    refine lt_of_lt_of_le ?_ high
    change _ < κ*Q
    linarith only [mul_pos kp qp]
  obtain ⟨S,big⟩ := ((attained_losses run st tb bt).eventually_const_lt near).exists
  obtain ⟨E,_,above,first⟩ := retain_rows S (loss u t b) (fun p => R ≤ length p)
    (κ/4*Q) (fun G _ bad => (losses_le_work run st tb bt G fun y hy =>
      band.work y ⟨rt.trans hy.1,hy.2⟩ R one G fun p hp => le_of_not_ge (bad p hp)).trans low)
  have unpaid (G : Finset Lattice) (sub : G ⊆ E)
      (bad : ∀ p ∈ G, ¬ selectionCost u g r a₀ T p < σ/1000 * loss u t b p) :
      (∑ p ∈ G, loss u t b p) ≤ κ/4*Q := by
    have bound := (tail a₀ R one G fun p hp => above p (sub hp)).trans cost
    have rp := zero_lt_one.trans_le one
    apply le_of_mul_le_mul_left _ ep
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun p hp => le_of_not_gt (bad p hp)).trans
      (le_of_mul_le_mul_left bound (by positivity))
  obtain ⟨G,sub,cheap,second⟩ := retain_rows E (loss u t b) _ (κ/4*Q) unpaid
  have paid (p) (hp : p ∈ G) := paid_row run hr rt tb bt sp small (cheap p hp)
  have key : 1 ≤ K/√(b-t) := (one_le_div dp').mpr (short.trans ko)
  obtain ⟨F,part,below,third⟩ := retain_rows G (loss u t b) (fun p => length p ≤ K/√(b-t))
    (κ/4*Q) (fun X hx bad => high_losses rt tb band key large X
      (fun p hp => le_of_not_ge (bad p hp)) (fun p hp => (paid p (hx hp)).2.2.1))
  have far (p) (hp : p ∈ F) := mr.trans (above p (sub (part hp)))
  have size (p) (hp : p ∈ F) : length p ^ 2 * (b-t) ≤ K^2 := by
    have bound := (le_div_iff₀ dp').mp (below p hp)
    simpa only [mul_pow,sq_sqrt (sub_nonneg.mpr tb.le)] using pow_le_pow_left₀
      (mul_nonneg (show 0 ≤ length p from norm_nonneg _) dp'.le) bound 2
  refine ⟨F,Finset.disjoint_left.mpr ?_,?_,size,?_,?_⟩
  · intro p hp mem
    have le : length p ≤ ∑ q ∈ H, length q :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) mem
    exact ((le.trans_lt (lt_add_of_pos_left _ zero_lt_one)).not_ge (far p hp))
  · intro p hp
    obtain ⟨lost,tiny,_,early⟩ := paid p (part hp)
    refine ⟨mo.trans (far p hp),?_,lost,tiny,early⟩
    rw [show 4*σ = exp (-2*K^2) by unfold σ; ring]
    exact exp_le_exp.mpr (by linarith only [size p hp])
  · intro p hp
    exact exactCut.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans one) (above p (sub (part hp))) 2)
      (mul_nonneg lp.le (sub_nonneg.mpr tb.le)))
  change κ/8*Q < _
  linarith only [first,second,third,big]

/-- Forget the lower cutoff when only a fresh finite band is needed. -/
theorem selected_rows (run : Run u g s T) (hr : r ∈ Ico s T) {C κ : ℝ}
    (co : 1 ≤ C) (kp : 0 < κ) :
    ∃ K σ : ℝ, 1 ≤ K ∧ 0 < σ ∧ σ ≤ 1/4 ∧
      ∀ a₀ ∈ Ico r T, ∀ H : Finset Lattice, ∃ z < T, ∀ t b L : ℝ,
      z < t → a₀ < t → t < b → b < T → BandBounds u r b L C →
      κ*(L*√(b-t)) ≤ score u t b → ∃ F : Finset Lattice, Disjoint F H ∧
      (∀ p ∈ F, ReadyRow u g r a₀ t b T σ p) ∧
      (∀ p ∈ F, length p ^ 2 * (b-t) ≤ K^2) ∧
      κ/8*(L*√(b-t)) < ∑ p ∈ F, loss u t b p := by
  obtain ⟨K,σ,ko,sp,small,pick⟩ := selected_rows_range run hr co kp
  refine ⟨K,σ,ko,sp,small,fun a₀ ha H => ?_⟩
  obtain ⟨z,zt,good⟩ := pick a₀ ha H
  refine ⟨z,zt,fun t b L late early tb bt band high => ?_⟩
  obtain ⟨F,fresh,rows,upper,_,large⟩ := good t b L late early tb bt band high
  exact ⟨F,fresh,rows,upper,large⟩

end
end APulso.CutFlow
