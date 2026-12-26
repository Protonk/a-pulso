import APulso.Oblique
import APulso.Heat

/-! The difference mode has radius √2, the same as the norm of its
polarization. Its inverse-frequency mass is just the absolute amplitude. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability
noncomputable section

namespace Wave

/-- A real transverse wave decays on the line through its initial field. -/
theorem sine_line (p : Mode) (x : ℝ) :
    HeatLine (length p.k) (sine p x) (fun c => sine p (c*x)) (minusOne (sine p x).val) := by
  have pos : 0 < length p.k := zero_lt_one.trans_le (frequency_gap p.nz)
  refine ⟨pos, fun c => ?_, fun _ => sine_eigen _ _, ?_⟩
  · rw [sine_scaled p (c*x), sine_scaled p x, mul_smul]
  · rw [sine_size, sine_wiener, mul_inv_cancel_left₀ pos.ne']

theorem sine_plus (p : Mode) (x : ℝ) :
    plusOne (sine p x).val = length p.k * wiener (sine p x).val := by
  unfold plusOne wiener
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [profile, pow_one]
  by_cases h : k = p.k ∨ k = -p.k
  · rcases h with rfl | rfl
    · rfl
    · rw [MildState.length_neg]
  have zero : (sine p x).val k = 0 := rows_off p _ (by simpa using h)
  rw [zero, norm_zero, mul_zero, mul_zero]

end Wave

namespace Modes

theorem low_norm : ‖lowMode.v‖ = length lowMode.k :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (low_norm_sq.trans low_length_sq.symm)

theorem target_size (γ : ℝ) : minusOne (target γ).val = |γ/64| := by
  have pos := zero_lt_one.trans_le (frequency_gap lowMode.nz)
  rw [target, Wave.sine_size, low_norm, mul_comm |γ/64|, inv_mul_cancel_left₀ pos.ne']

theorem target_G (γ : ℝ) : observable (target γ) = Real.exp (-((γ/64)^2)/2) := by
  have r := (Wave.sine_line lowMode (γ/64)).reading
  rw [← target, target_size, sq_abs] at r
  exact r

theorem target_plus (γ : ℝ) (h : |γ| ≤ 1) : plusOne (target γ).val ≤ 1 := by
  rw [target, Wave.sine_plus, Wave.sine_wiener, low_norm, mul_left_comm, ← pow_two,
    low_length_sq, abs_div]
  norm_num
  linarith

theorem target_mass (γ : ℝ) (h : |γ| ≤ 1) : wiener (target γ).val ≤ 1 := by
  have upper := target_plus γ h
  rw [target, Wave.sine_plus] at upper
  exact (le_mul_of_one_le_left (tsum_nonneg fun _ => norm_nonneg _)
    (frequency_gap lowMode.nz)).trans upper

end Modes
end
end APulso
