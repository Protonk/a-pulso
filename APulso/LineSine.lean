import APulso.LineScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The adjacent sine ratios for a path on at most h vertices.
The sine vanishes at both outer positions, so the first weight is
zero and the last uses the full allowance. -/

namespace APulso.LinePath
open Real
noncomputable section

def rate (h : ℕ) : ℝ := cos (π / ((h:ℝ) + 1))

theorem rate_bounds {h : ℕ} (hh : 0 < h) : 0 ≤ rate h ∧ rate h ≤ 1 := by
  have one : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  exact ⟨cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (by positivity),
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)⟩, cos_le_one _⟩

theorem rate_two : rate 2 = 1/2 := by
  rw [rate, show ((2:ℕ):ℝ) + 1 = 3 by norm_num, cos_pi_div_three]

private theorem recurrence (θ : ℝ) (i : ℕ) :
    sin ((i:ℝ) * θ) + sin (((i+2:ℕ):ℝ) * θ) =
      2 * cos θ * sin (((i+1:ℕ):ℝ) * θ) := by
  let x := ((i:ℝ) + 1) * θ
  push_cast
  rw [show (i:ℝ) * θ = x - θ by unfold x; ring,
    show ((i:ℝ) + 2) * θ = x + θ by unfold x; ring, sin_sub, sin_add]
  unfold x
  ring

theorem fraction {h : ℕ} (hh : 0 < h) :
    ∃ r : ℕ → ℝ, r 0 = 0 ∧ (∀ i, i < h → 0 ≤ r i ∧ r i ≤ 2*rate h) ∧
      ∀ i, i+1 < h → (2*rate h-r i) * r (i+1) = 1 := by
  let θ := π / ((h:ℝ) + 1)
  let a (i : ℕ) := sin ((i:ℝ) * θ)
  have den : 0 < (h:ℝ) + 1 := add_pos (Nat.cast_pos.mpr hh) zero_lt_one
  have pos : 0 < θ := div_pos pi_pos den
  have full : ((h+1:ℕ):ℝ) * θ = π := by
    push_cast
    exact mul_div_cancel₀ _ den.ne'
  have nn (i : ℕ) (hi : i ≤ h+1) : 0 ≤ a i :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) pos.le).trans_eq full)
  have mid (i : ℕ) (hi : i < h) : 0 < a (i+1) :=
    sin_pos_of_pos_of_lt_pi (by positivity)
      ((mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ hi)) pos).trans_eq full)
  have step (i : ℕ) (hi : i < h) :
      2*rate h - a i / a (i+1) = a (i+2) / a (i+1) := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (mid i hi).ne', add_comm (a (i+2))]
    exact (recurrence θ i).symm
  refine ⟨fun i => a i / a (i+1), by simp [a], fun i hi => ?_, fun i hi => ?_⟩
  · refine ⟨div_nonneg (nn i (by omega)) (mid i hi).le, sub_nonneg.mp ?_⟩
    rw [step i hi]
    exact div_nonneg (nn _ (by omega)) (mid i hi).le
  rw [step i (by omega), div_mul_div_cancel₀ (mid i (by omega)).ne']
  exact div_self (mid (i+1) hi).ne'

end
end APulso.LinePath
