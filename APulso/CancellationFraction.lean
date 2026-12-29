import APulso.Cancellation
import APulso.CancellationCost

/-! Continued fractions for the ratios of consecutive required rows.
Start at row two so that each denominator is strictly positive. -/

namespace APulso.Agreement
open OddPair Real
noncomputable section

theorem delay_pos (j : ℕ) (t : ℝ) : 0 < delay (j+2) t := by
  have h := leading_pos 0 j
  exact lt_of_lt_of_le (by positivity) (growth_lower 0 j t)

/-- The ratio at row j+2. The first denominator is P₂ = 1. -/
def ratio (j : ℕ) (t : ℝ) := delay (j+3) t / delay (j+2) t

theorem ratio_pos (j : ℕ) (t : ℝ) : 0 < ratio j t :=
  div_pos (delay_pos (j+1) t) (delay_pos j t)

theorem ratio_zero (t : ℝ) : ratio 0 t = 4 * (4 * exp t) := by
  have dh : deriv (delay 2) t = 0 := by
    have he : delay 2 = fun _ => 1 := funext delay_two
    rw [he]; simp
  rw [ratio, delay_next 1 t]
  norm_num [dh]
  ring

/-- The partial quotient includes the logarithmic derivative of the
polynomial already used. Replacing the shear by its value too early
loses this term. -/
theorem ratio_next (j : ℕ) (t : ℝ) :
    ratio (j+1) t = 4 * exp t * (((j:ℝ)+3)^2 +
      deriv (delay (j+3)) t / delay (j+3) t) + (ratio j t)⁻¹ := by
  have p := (delay_pos (j+1) t).ne'
  change delay (j+4) t / delay (j+3) t = _
  rw [delay_next (j+2), ratio, inv_div]
  push_cast
  field_simp
  ring

theorem ratio_product (k : ℕ) (t : ℝ) :
    ∏ j ∈ Finset.range k, ratio j t = delay (k+2) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,ih,ratio,mul_div_cancel₀ _ (delay_pos k t).ne']

end
end APulso.Agreement
