import APulso.CutBalance

/-! Charge the integrated heat and the trace to the net nonlinear
gain of each row. Take the positive part after integrating in time. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

def gain (u : ℝ → State) (r T : ℝ) (p : Lattice) : ℝ :=
  max (-(∫ q in r..T, out (u q) {p})) 0

theorem gain_nn (u : ℝ → State) (r T : ℝ) (p : Lattice) : 0 ≤ gain u r T p :=
  le_max_right _ _

variable {u g : ℝ → State} {s T r : ℝ}

private theorem force_charge (v f : State) (p : Lattice) {w : ℝ}
    (nn : 0 ≤ w) (cap : w ≤ length p ^ 2) :
    2 * w * inner ℝ (v.val p) (f.val p) ≤ w * profile 1 v.val p ^ 2 + ‖f.val p‖^2 := by
  have a := sq_nonneg ‖w • v.val p - f.val p‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg nn, real_inner_smul_left] at a
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap nn) (sq_nonneg ‖v.val p‖)
  rw [profile, pow_one]
  linarith only [a,b]

private theorem force_row (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    IntervalIntegrable (fun q => ‖(g q).val p‖^2) volume r T :=
  (((OutputMass.row_cont h.force3 p).norm.pow 2).mono
    (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2.le

private theorem heat_row (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    IntervalIntegrable (fun q => profile 1 (u q).val p ^ 2) volume r T := by
  simpa only [Finset.sum_singleton] using heat_integrable h hr {p}

/-- The force costs only its unweighted square, even when the
weight is the full squared frequency. This also covers the zero row. -/
theorem signed_gain_row (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice)
    {w : ℝ} (nn : 0 ≤ w) (cap : w ≤ length p ^ 2) :
    w * ‖trace u T p‖^2 + (∫ q in r..T, w * profile 1 (u q).val p ^ 2) ≤
      w * ‖(u r).val p‖^2 + (∫ q in r..T, ‖(g q).val p‖^2) + w * (-(∫ q in r..T, out (u q) {p})) := by
  have pair := force_integrable h hr {p}
  simp only [Finset.sum_singleton] at pair
  have heat := (heat_row h hr p).const_mul w
  have force := force_row h hr p
  have pay := intervalIntegral.integral_mono_on hr.2.le (pair.const_mul (2*w))
    (heat.add force) (fun q _ => force_charge _ _ p nn cap)
  rw [intervalIntegral.integral_add heat force, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at pay
  rw [balance h hr {p}, intervalIntegral.integral_const_mul]
  simp only [Finset.sum_singleton]
  linarith only [pay]

theorem gain_row (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice)
    {w : ℝ} (nn : 0 ≤ w) (cap : w ≤ length p ^ 2) :
    w * ‖trace u T p‖^2 + (∫ q in r..T, w * profile 1 (u q).val p ^ 2) ≤
      w * ‖(u r).val p‖^2 + (∫ q in r..T, ‖(g q).val p‖^2) + w * gain u r T p :=
  (signed_gain_row h hr p nn cap).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_max_left _ _) nn))

theorem weighted_integrable (h : Run u g s T) (hr : r ∈ Ico s T)
    (F : Finset Lattice) (w : Lattice → ℝ) :
    IntervalIntegrable (fun q => ∑ p ∈ F, w p * profile 1 (u q).val p ^ 2) volume r T := by
  let a (p : Lattice) (q : ℝ) := w p * profile 1 (u q).val p ^ 2
  have each (p) (_ : p ∈ F) : IntervalIntegrable (a p) volume r T :=
    (heat_row h hr p).const_mul _
  change IntervalIntegrable (fun q => ∑ p ∈ F, a p q) volume r T
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each

theorem signed_weighted (h : Run u g s T) (hr : r ∈ Ico s T)
    (F : Finset Lattice) (w : Lattice → ℝ) (nn : ∀ p, 0 ≤ w p)
    (cap : ∀ p, w p ≤ length p ^ 2) :
    (∑ p ∈ F, w p * ‖trace u T p‖^2) +
      (∫ q in r..T, ∑ p ∈ F, w p * profile 1 (u q).val p ^ 2) ≤
    Brocot.slopeSize (u r) + (∫ q in r..T, energy (g q)) + ∑ p ∈ F, w p * (-(∫ q in r..T, out (u q) {p})) := by
  have heat (p) (_ : p ∈ F) := (heat_row h hr p).const_mul (w p)
  have data : (∑ p ∈ F, w p * ‖(u r).val p‖^2) ≤ Brocot.slopeSize (u r) := by
    have a := Brocot.squares (u r) 1 (by decide)
    apply le_trans _ ((a.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq a.tsum_eq)
    refine Finset.sum_le_sum fun p _ => ?_
    rw [profile, pow_one, mul_pow]
    exact mul_le_mul_of_nonneg_right (cap p) (sq_nonneg _)
  have force : (∑ p ∈ F, ∫ q in r..T, ‖(g q).val p‖^2) ≤ ∫ q in r..T, energy (g q) := by
    let f (p : Lattice) (q : ℝ) := ‖(g q).val p‖^2
    have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume r T := force_row h hr p
    have left : IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume r T := by
      simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
    have right := ((RelayCost.energy_cont h.force3).mono
      (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc (μ := volume) hr.2.le
    rw [← intervalIntegral.integral_finsetSum each]
    apply intervalIntegral.integral_mono_on hr.2.le left right
    intro q _
    have a := LineSupply.energy_sum (g q)
    exact (a.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq a.tsum_eq
  have total := Finset.sum_le_sum (s := F) (fun p _ => signed_gain_row h hr p (nn p) (cap p))
  simp only [Finset.sum_add_distrib] at total
  rw [intervalIntegral.integral_finsetSum heat]
  exact total.trans (add_le_add (add_le_add data force) le_rfl)

theorem weighted (h : Run u g s T) (hr : r ∈ Ico s T)
    (F : Finset Lattice) (w : Lattice → ℝ) (nn : ∀ p, 0 ≤ w p)
    (cap : ∀ p, w p ≤ length p ^ 2) :
    (∑ p ∈ F, w p * ‖trace u T p‖^2) +
      (∫ q in r..T, ∑ p ∈ F, w p * profile 1 (u q).val p ^ 2) ≤
    Brocot.slopeSize (u r) + (∫ q in r..T, energy (g q)) + ∑ p ∈ F, w p * gain u r T p :=
  (signed_weighted h hr F w nn cap).trans (add_le_add le_rfl (Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (nn p)))

private theorem linear_term (p : Lattice) (x : Coeffs) :
    length p * profile 1 x p ^ 2 = length p ^ 3 * ‖x p‖^2 := by
  rw [profile, pow_one, mul_pow]
  ring

theorem linear_integrable (h : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    IntervalIntegrable (fun q => ∑ p ∈ F, length p ^ 3 * ‖(u q).val p‖^2) volume r T := by
  simpa only [linear_term] using weighted_integrable h hr F length

/-- One power of the length in the price of net gain pays for
three powers in the integrated row squares. -/
theorem linear (h : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    (∑ p ∈ F, length p * ‖trace u T p‖^2) +
      (∫ q in r..T, ∑ p ∈ F, length p ^ 3 * ‖(u q).val p‖^2) ≤
    Brocot.slopeSize (u r) + (∫ q in r..T, energy (g q)) + ∑ p ∈ F, length p * gain u r T p := by
  have cap (p : Lattice) : length p ≤ length p ^ 2 := by
    by_cases hp : p = 0
    · simp [hp, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    exact le_self_pow₀ (frequency_gap hp) (by decide)
  simpa only [linear_term] using weighted h hr F length (fun _ => norm_nonneg _) cap

theorem quadratic (h : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    (∑ p ∈ F, length p ^ 2 * ‖trace u T p‖^2) +
      (∫ q in r..T, ∑ p ∈ F, length p ^ 4 * ‖(u q).val p‖^2) ≤
    Brocot.slopeSize (u r) + (∫ q in r..T, energy (g q)) + ∑ p ∈ F, length p ^ 2 * gain u r T p := by
  have term (p : Lattice) (x : Coeffs) :
      length p ^ 2 * profile 1 x p ^ 2 = length p ^ 4 * ‖x p‖^2 := by
    rw [profile, pow_one, mul_pow]
    ring
  simpa only [term] using weighted h hr F (fun p => length p ^ 2) (fun _ => sq_nonneg _) (fun _ => le_rfl)

end
end APulso.CutFlow
