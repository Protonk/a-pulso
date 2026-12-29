import APulso.AgreementPrice
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The exact cost of recovering the common rows from one rate
grows as half the logarithm of the number of common levels. -/

namespace APulso.Agreement
open Finset
noncomputable section

private theorem inv_le_weight (k : ℕ) :
    (2*((k:ℝ)+1))⁻¹ ≤ weight k := by
  by_cases h : k = 0
  · norm_num [weight,h]
  rw [weight,if_neg h]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Shift the harmonic sum by one place to include the central pair. -/
theorem price_harmonic (N : ℕ) :
    (harmonic (N+1) : ℝ) ≤ 2 * price N ∧ 2 * price N ≤ 1 + (harmonic N : ℝ) := by
  induction N with
  | zero => norm_num [price,weight]
  | succ N ih =>
    have add : price (N+1) = price N + weight (N+1) := sum_range_succ ..
    have low := inv_le_weight (N+1)
    have high := weight_le_inv (Nat.succ_pos N)
    rw [add,harmonic_succ (N+1),harmonic_succ N]
    rw [harmonic_succ N] at ih
    push_cast at low high ih ⊢
    rw [mul_inv_rev] at low high
    constructor <;> linarith

/-- Uniform bounds including cutoff zero. -/
theorem price_log (N : ℕ) :
    Real.log ((N:ℝ)+1)/2 ≤ price N ∧ price N ≤ Real.log ((N:ℝ)+1)/2 + 1 := by
  obtain ⟨lo,hi⟩ := price_harmonic N
  have lower := log_add_one_le_harmonic N
  have upper := harmonic_le_one_add_log (N+1)
  have step : (harmonic N : ℝ) ≤ harmonic (N+1) := by
    rw [harmonic_succ, Rat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  push_cast at lower upper
  constructor <;> linarith

/-- At any fixed positive shear, even the finite plateaux exceed
every proposed price for the first rate alone. -/
theorem no_uniform_price {d : ℝ} (hd : 0 < d) (K : ℝ) :
    ∃ N : ℕ, K * firstSize (transfer d (plateau N 1)) N < d * commonSize (plateau N 1) N := by
  obtain ⟨N,large⟩ := exists_nat_gt (Real.exp (2*K))
  have log := (Real.lt_log_iff_exp_lt (show 0 < (N:ℝ)+1 by positivity)).mpr
    (large.trans (lt_add_one _))
  have hk : K < price N := by linarith only [log,(price_log N).1]
  refine ⟨N,?_⟩
  obtain ⟨l,r⟩ := plateau_sizes N 1 d
  rw [l,r,abs_one,mul_one,mul_one,abs_of_pos hd]
  linarith only [mul_lt_mul_of_pos_right hk hd]

end
end APulso.Agreement
