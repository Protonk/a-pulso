import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith

/-! Isolate one positive integer rate in a cosine average. Among
the other square roots the closest is the next one above it. -/

namespace APulso.RateSpacing
open Real
noncomputable section

def gap (r : ℕ) := √((r : ℝ) + 1) - √r

theorem gap_pos (r : ℕ) : 0 < gap r :=
  sub_pos.mpr (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (lt_add_one _))

theorem gap_le_diff {n r : ℕ} (ne : n ≠ r) : gap r ≤ |√n - √r| := by
  rcases lt_or_gt_of_ne ne with h | h
  · have step : (n : ℝ) + 1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt h)
    have le := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr h.le)
    have next := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (r : ℝ) + 1 by linarith only [step])
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le)]
    apply le_of_mul_le_mul_right _ (show 0 < √((r : ℝ)+1) + √r by positivity)
    unfold gap
    linarith only [step, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr next),
      Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg r),
      Real.sq_sqrt (show 0 ≤ (r : ℝ)+1 by positivity)]
  · have step : (r : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact (sub_le_sub (Real.sqrt_le_sqrt step) (le_refl (√r))).trans (le_abs_self _)

theorem gap_le_sum (n : ℕ) {r : ℕ} (hr : 0 < r) : gap r ≤ √n + √r := by
  have h := gap_le_diff hr.ne
  rw [Nat.cast_zero, sqrt_zero, zero_sub, abs_neg, abs_of_nonneg (sqrt_nonneg _)] at h
  exact h.trans (le_add_of_nonneg_left (sqrt_nonneg _))

/-- The difference and sum frequencies after N averages of radius R. -/
def weight (n r : ℕ) (R : ℝ) (N : ℕ) :=
  sinc (R * (√n - √r)) ^ N + sinc (R * (√n + √r)) ^ N

private theorem sinc_bound {r : ℕ} {R x : ℝ} (hR : 0 < R) (hx : gap r ≤ |x|) (N : ℕ) :
    |sinc (R * x) ^ N| ≤ (1 / (R * gap r)) ^ N := by
  have pos := mul_pos hR (gap_pos r)
  have le : R * gap r ≤ |R * x| := by
    rw [abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hx hR.le
  rw [abs_pow, sinc_of_ne_zero (abs_pos.mp (pos.trans_le le)), abs_div]
  exact pow_le_pow_left₀ (by positivity) (div_le_div₀ zero_le_one (abs_sin_le_one _) pos le) N

/-- The resonant difference contributes one exactly. Both remaining
error terms have the same bound, uniformly in the source rate n. -/
theorem weight_bound (n : ℕ) {r : ℕ} {R : ℝ} (hr : 0 < r) (hR : 0 < R) (N : ℕ) :
    |weight n r R N - (if n = r then 1 else 0)| ≤ 2 * (1 / (R * gap r)) ^ N := by
  rw [weight, add_sub_right_comm, two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases ne : n = r
    · have := gap_pos r
      simp only [ne, sub_self, mul_zero, sinc_zero, one_pow, if_true, abs_zero]
      positivity
    · rw [if_neg ne, sub_zero]
      exact sinc_bound hR (gap_le_diff ne) N
  · exact sinc_bound hR ((gap_le_sum n hr).trans (le_abs_self _)) N

end
end APulso.RateSpacing
