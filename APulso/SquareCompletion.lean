import APulso.SquareRemainder

/-! A diameter estimate for a nonlinear row of all completions under
a common Z bound. Only interactions with two long inputs can differ. -/

namespace APulso.SquareCompletion
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot FourierProducts RelayRoots
noncomputable section

variable {R D : ℝ} {u v : State} {k q : Lattice}

private def budget (u : State) (k : Lattice) (r : ℝ) (q : Lattice) : ℝ :=
  length k / (2*r^3) * (length q ^ 3 * ‖u.val q‖ ^ 2 +
    length (k-q) ^ 3 * ‖u.val (k-q)‖ ^ 2)

private theorem sum_budget (u : State) (k : Lattice) {r : ℝ} (hr : 0 < r) :
    HasSum (budget u k r) (length k * Z u / r^3) := by
  rw [show length k * Z u / r^3 = length k / (2*r^3) * (Z u + Z u) by field_simp; ring]
  exact ((Z_sum u).add ((Equiv.subLeft k).hasSum_iff.mpr (Z_sum u))).mul_left _

private theorem bound (u : State) {r : ℝ} (hr : 0 < r)
    (a : r ≤ length q) (b : r ≤ length (k-q)) :
    ‖incoming u k q‖ ≤ budget u k r q := by
  apply (ReturnQuota.at_output u k q).trans
  unfold budget
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le a 3) (sq_nonneg ‖u.val q‖)
  have y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le b 3) (sq_nonneg ‖u.val (k-q)‖)
  linarith only [x, y, mul_nonneg (pow_nonneg hr.le 3)
    (sq_nonneg (‖u.val q‖ - ‖u.val (k-q)‖))]

private theorem both_long (one : R < length q ∨ R < length (k-q)) :
    R - length k ≤ length q ∧ R - length k ≤ length (k-q) := by
  have h (a : Lattice) : length (k-a) ≤ length k + length a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (RelayOrders.longest_le k a))
  have h' := h (k-q)
  rw [sub_sub_cancel] at h'
  have hq := h q
  have nk : 0 ≤ length k := norm_nonneg _
  rcases one with e|e <;> constructor <;> linarith

/-- Both states can use the whole allowance. No assumptions are made
about how either was reached. -/
theorem diameter (hk : length k < R) (hu : Z u ≤ D) (hv : Z v ≤ D)
    (same : ∀ j, length j ≤ R → u.val j = v.val j) :
    ‖bilinear u.val u.val k - bilinear v.val v.val k‖ ≤ 2 * length k * D / (R-length k)^3 := by
  have hr := sub_pos.mpr hk
  refine (((incoming_sum u k).sub (incoming_sum v k)).norm_le_of_bounded
    ((sum_budget u k hr).add (sum_budget v k hr)) ?_).trans ?_
  · intro q
    by_cases both : length q ≤ R ∧ length (k-q) ≤ R
    · rw [incoming_eq, incoming_eq, same _ both.1, same _ both.2, sub_self, norm_zero]
      unfold budget
      have h1 : 0 ≤ length k := norm_nonneg _
      have h2 : 0 ≤ length q := norm_nonneg _
      have h3 : 0 ≤ length (k-q) := norm_nonneg _
      positivity
    push Not at both
    have h := both_long (k := k) (q := q) (R := R) (or_iff_not_imp_left.mpr
      (fun a => both (le_of_not_gt a)))
    exact (norm_sub_le ..).trans (add_le_add (bound u hr h.1 h.2) (bound v hr h.1 h.2))
  · rw [← add_div, ← mul_add, mul_assoc, mul_left_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith

end
end APulso.SquareCompletion
