import APulso.CutLoss
import APulso.CutLimit
import APulso.TerminalLaplacian

/-! Keep the starting date fixed and move the end of a row's net loss.
Only intervals with nonnegative signed loss can change its positive part.
On these intervals the row equation bounds the actual coefficient by
the earlier coefficient and the prescribed force. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r a b t : ℝ}

/-- The part of the row estimate that depends on its starting value. -/
def lossBudget (u g : ℝ → State) (r T : ℝ) (p : Lattice) : ℝ :=
  profile 1 (u r).val p ^ 2 + ∫ q in r..T, ‖(g q).val p‖ ^ 2

def lossSpeed (u g : ℝ → State) (s r T : ℝ) (p : Lattice) : ℝ :=
  2 * RelayLate.reserve (u s) g s T * Real.sqrt (lossBudget u g r T p)

theorem lossSpeed_nn (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    0 ≤ lossSpeed u g s r T p :=
  mul_nonneg (mul_nonneg zero_le_two ((energy_nn _).trans (h.energy_le hr)))
    (Real.sqrt_nonneg _)

/-- Sum the weighted launch and force squares before taking a square root. -/
private theorem lossBudget_bound (h : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    (∑ p ∈ F, length p ^ 4 * lossBudget u g r T p) ≤
      sizeAt 3 (u r).val ^ 2 + ∫ q in r..T, sizeAt 2 (g q).val ^ 2 := by
  have eq (p : Lattice) : length p ^ 4 * lossBudget u g r T p =
      profile 3 (u r).val p ^ 2 + ∫ q in r..T, profile 2 (g q).val p ^ 2 := by
    have term (q) : profile 2 (g q).val p ^ 2 = length p ^ 4 * ‖(g q).val p‖ ^ 2 := by
      rw [profile, mul_pow, ← pow_mul]
    simp_rw [term]
    rw [intervalIntegral.integral_const_mul, lossBudget, mul_add, profile, profile]
    ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  have launch := Brocot.squares (u r) 3 (by decide)
  apply add_le_add ((launch.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq
    launch.tsum_eq)
  let f (p : Lattice) (q : ℝ) := profile 2 (g q).val p ^ 2
  have each (p : Lattice) (_ : p ∈ F) : IntervalIntegrable (f p) volume r T :=
    ((((OutputMass.row_cont h.force3 p).norm.const_mul (length p ^ 2)).pow 2).mono
      (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2.le
  have total : IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume r T := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have cont : ContinuousOn (fun q => sizeAt 2 (g q).val ^ 2) (Icc r T) := by
    simp_rw [← TerminalLaplacian.size]
    exact (((lowerOperator 1).continuous.comp_continuousOn h.force3).norm.pow 2).mono
      (Icc_subset_Icc_left hr.1)
  rw [← intervalIntegral.integral_finsetSum each]
  apply intervalIntegral.integral_mono_on hr.2.le total (cont.intervalIntegrable_of_Icc hr.2.le)
  intro q _
  have sq := Brocot.squares (g q) 2 (by decide)
  exact (sq.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq sq.tsum_eq

private theorem lossSpeed_partial (h : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    (∑ p ∈ F, lossSpeed u g s r T p) ≤
      2 * RelayLate.reserve (u s) g s T * (Real.sqrt (∑' p, 1 / length p ^ 4) *
        Real.sqrt (sizeAt 3 (u r).val ^ 2 + ∫ q in r..T, sizeAt 2 (g q).val ^ 2)) := by
  simp only [lossSpeed, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two ((energy_nn _).trans (h.energy_le hr)))
  let A (p : Lattice) := 1 / length p ^ 2
  let B (p : Lattice) := length p ^ 2 * Real.sqrt (lossBudget u g r T p)
  have product (p : Lattice) : Real.sqrt (lossBudget u g r T p) = A p * B p := by
    by_cases hp : p = 0
    · simp [hp, A, B, lossBudget, profile, (u r).property.1.1, (g _).property.1.1]
    have lp := (zero_lt_one.trans_le (frequency_gap hp)).ne'
    unfold A B
    field_simp
  have first : (∑ p ∈ F, A p ^ 2) ≤ ∑' p, 1 / length p ^ 4 := by
    simpa only [A, div_pow, one_pow, ← pow_mul] using
      Lifetime.LatticeBound.summable_inverse_fourth.sum_le_tsum F (fun _ _ => by positivity)
  have second (p : Lattice) : B p ^ 2 = length p ^ 4 * lossBudget u g r T p := by
    have nn : 0 ≤ lossBudget u g r T p := add_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg hr.2.le fun _ _ => sq_nonneg _)
    unfold B
    rw [mul_pow, ← pow_mul, Real.sq_sqrt nn]
  simp_rw [product]
  apply (Real.sum_mul_le_sqrt_mul_sqrt F A B).trans
  refine mul_le_mul (Real.sqrt_le_sqrt first)
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simp_rw [second]
  exact lossBudget_bound h hr F

theorem lossSpeed_summable (h : Run u g s T) (hr : r ∈ Ico s T) :
    Summable (lossSpeed u g s r T) :=
  summable_of_sum_le (lossSpeed_nn h hr) (lossSpeed_partial h hr)

theorem lossSpeed_total (h : Run u g s T) (hr : r ∈ Ico s T) :
    (∑' p, lossSpeed u g s r T p) ≤
      2 * RelayLate.reserve (u s) g s T * (Real.sqrt (∑' p, 1 / length p ^ 4) *
        Real.sqrt (sizeAt 3 (u r).val ^ 2 + ∫ q in r..T, sizeAt 2 (g q).val ^ 2)) :=
  Real.tsum_le_of_sum_le (lossSpeed_nn h hr) (lossSpeed_partial h hr)

/-- When the signed loss is nonnegative, the current squared coefficient
weighted by the squared frequency fits the budget from the starting date. -/
private theorem row_budget (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice)
    (ht : t ∈ Ioo r T) (outward : 0 ≤ ∫ q in r..t, out (u q) {p}) :
    profile 1 (u t).val p ^ 2 ≤ lossBudget u g r T p := by
  have st := hr.1.trans ht.1.le
  have past : Run u g s t :=
    ⟨hr.1.trans_lt ht.1, h.force.mono (Icc_subset_Icc_right ht.2.le),
      fun q hq => h.arc q ⟨hq.1,hq.2.trans ht.2⟩⟩
  have cap := signed_gain_row past ⟨hr.1,ht.1⟩ p (sq_nonneg _) le_rfl
  rw [past.trace_eq (v := u) (fun _ _ => rfl) (h.arc t ⟨st,ht.2⟩)] at cap
  have heat := intervalIntegral.integral_nonneg (μ := volume) (f := fun q =>
    length p ^ 2 * profile 1 (u q).val p ^ 2) ht.1.le
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have force : IntervalIntegrable (fun q => ‖(g q).val p‖^2) volume r T :=
    (((OutputMass.row_cont h.force3 p).norm.pow 2).mono
      (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2.le
  have part := intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2.le
    (Eventually.of_forall fun _ => sq_nonneg _) force
  rw [lossBudget, profile, profile, pow_one, mul_pow, mul_pow]
  linarith only [cap, heat, part, mul_nonneg (sq_nonneg (length p)) outward]

private theorem work_bound (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice)
    (ht : t ∈ Ioo r T) (outward : 0 ≤ ∫ q in r..t, out (u q) {p}) :
    ‖out (u t) {p}‖ ≤ lossSpeed u g s r T p := by
  have cap := Real.le_sqrt_of_sq_le (row_budget h hr p ht outward)
  have e := h.energy_le ⟨hr.1.trans ht.1.le,ht.2⟩
  have n := (Trip.nonlinear (u t) p).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
  rw [out, Finset.sum_singleton, norm_neg, LineWork.work, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left n (norm_nonneg _))) zero_le_two).trans
  rw [lossSpeed, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [profile, pow_one] at cap
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left cap ((energy_nn _).trans e))

/-- If a continuous scalar is Lipschitz on every interval where it
is positive, its positive part obeys the same bound everywhere. -/
private theorem positive_increment {f : ℝ → ℝ} {L : ℝ} (nn : 0 ≤ L) (ab : a ≤ b)
    (cont : ContinuousOn f (Icc a b))
    (inc : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ z ∈ Ioo x y, 0 < f z) →
      |f y - f x| ≤ L * (y-x)) :
    |max (f b) 0 - max (f a) 0| ≤ L * (b-a) := by
  by_cases nonempty : (Icc a b ∩ f ⁻¹' Iic 0).Nonempty
  · have compact := cont.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
    obtain ⟨x,first⟩ := compact.exists_isLeast nonempty
    obtain ⟨y,last⟩ := compact.exists_isGreatest nonempty
    have hx := first.1.1
    have hy := last.1.1
    have fx : f x ≤ 0 := first.1.2
    have fy : f y ≤ 0 := last.1.2
    have ax := inc a x le_rfl hx.1 hx.2 (fun z hz => lt_of_not_ge fun hz' =>
      hz.2.not_ge (first.2 ⟨⟨hz.1.le,hz.2.le.trans hx.2⟩,hz'⟩))
    have yb := inc y b hy.1 hy.2 le_rfl (fun z hz => lt_of_not_ge fun hz' =>
      hz.1.not_ge (last.2 ⟨⟨hy.1.trans hz.1.le,hz.2.le⟩,hz'⟩))
    have bound := mul_nonneg nn (sub_nonneg.mpr ab)
    have ba : f a ≤ L * (b-a) := by
      linarith only [fx,(abs_le.mp ax).1,mul_le_mul_of_nonneg_left hx.2 nn]
    have bb : f b ≤ L * (b-a) := by
      linarith only [fy,(abs_le.mp yb).2,mul_le_mul_of_nonneg_left hy.1 nn]
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ (le_max_right _ _)).trans (max_le bb bound),
      (sub_le_self _ (le_max_right _ _)).trans (max_le ba bound)⟩
  exact (abs_max_sub_max_le_abs ..).trans (inc a b le_rfl ab le_rfl
    (fun z hz => lt_of_not_ge fun fz => nonempty ⟨z,Ioo_subset_Icc_self hz,fz⟩))

private theorem out_segment (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice)
    (ra : r ≤ a) (ab : a ≤ b) (bt : b ≤ T) :
    (∫ q in r..a, out (u q) {p}) + (∫ q in a..b, out (u q) {p}) =
      ∫ q in r..b, out (u q) {p} := by
  have int := integrable h hr {p}
  apply intervalIntegral.integral_add_adjacent_intervals
  · exact int.mono_set (by rw [uIcc_of_le ra, uIcc_of_le hr.2.le]
                           exact Icc_subset_Icc_right (ab.trans bt))
  · exact int.mono_set (by rw [uIcc_of_le ab, uIcc_of_le hr.2.le]
                           exact Icc_subset_Icc ra bt)

/-- The end of the interval can be the terminal date. The rate bound
is required only in the interior, where the run is attained. -/
theorem loss_increment (h : Run u g s T) (hr : r ∈ Ico s T)
    (ha : a ∈ Icc r T) (hb : b ∈ Icc r T) (p : Lattice) :
    |loss u r b p - loss u r a p| ≤ lossSpeed u g s r T p * |b-a| := by
  wlog ab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm b a]
    exact this hb ha (le_of_not_ge ab)
  rw [abs_of_nonneg (sub_nonneg.mpr ab)]
  let f (x : ℝ) := ∫ q in r..x, out (u q) {p}
  have c : ContinuousOn f (Icc a b) := by
    have full := intervalIntegral.continuousOn_primitive_interval' (integrable h hr {p})
      left_mem_uIcc
    rw [uIcc_of_le hr.2.le] at full
    exact full.mono (Icc_subset_Icc ha.1 hb.2)
  apply positive_increment (lossSpeed_nn h hr p) ab c
  intro x y ax xy yb pos
  have eq : f y - f x = ∫ q in x..y, out (u q) {p} :=
    sub_eq_of_eq_add' (out_segment h hr p (ha.1.trans ax) xy (yb.trans hb.2)).symm
  rw [eq, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr xy)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  have ne : ∀ᵐ q : ℝ, q ≠ y := by simp [ae_iff]
  rw [uIoc_of_le xy]
  filter_upwards [ne] with q hq hq'
  have lt := hq'.2.lt_of_ne hq
  exact work_bound h hr p ⟨(ha.1.trans ax).trans_lt hq'.1, lt.trans_le (yb.trans hb.2)⟩
    (pos q ⟨hq'.1,lt⟩).le

theorem loss_lipschitz (h : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ L : Lattice → ℝ, Summable L ∧ (∀ p, 0 ≤ L p) ∧
      ∀ a ∈ Icc r T, ∀ b ∈ Icc r T, ∀ p, |loss u r b p - loss u r a p| ≤ L p * |b-a| :=
  ⟨_, lossSpeed_summable h hr, lossSpeed_nn h hr, fun _ ha _ hb => loss_increment h hr ha hb⟩

/-- Overlap is the positive increase of the loss since the split,
using the same starting date for both losses. -/
theorem overlap_eq (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Icc r T) (p : Lattice) :
    min (loss u r T p) (loss u t T p) = max (loss u r T p - loss u r t p) 0 := by
  have identity (x y : ℝ) : min (max (x+y) 0) (max y 0) =
      max (max (x+y) 0 - max x 0) 0 := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  unfold loss
  rw [← out_segment h hr p ht.1 ht.2 le_rfl]
  exact identity _ _

theorem overlap_row (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Icc r T) (p : Lattice) :
    min (loss u r T p) (loss u t T p) ≤ lossSpeed u g s r T p * (T-t) := by
  rw [overlap_eq h hr ht]
  have inc := loss_increment h hr ht (right_mem_Icc.mpr hr.2.le) p
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at inc
  exact max_le ((le_abs_self _).trans inc) ((abs_nonneg _).trans inc)

/-- The constant depends on the attained start. No join is required. -/
theorem overlap_bound (h : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc r T,
      (∑' p, min (loss u r T p) (loss u t T p)) ≤ C * (T-t) := by
  refine ⟨∑' p, lossSpeed u g s r T p, tsum_nonneg (lossSpeed_nn h hr), fun t ht => ?_⟩
  have major := (lossSpeed_summable h hr).mul_right (T-t)
  have summ := Summable.of_nonneg_of_le (fun p => le_min (loss_nn ..) (loss_nn ..))
    (overlap_row h hr ht) major
  rw [← tsum_mul_right]
  exact summ.tsum_le_tsum (overlap_row h hr ht) major

end
end APulso.CutFlow
