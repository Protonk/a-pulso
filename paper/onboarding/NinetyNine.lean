import APulso.ThreadTurns
import Mathlib.Analysis.Real.Pi.Bounds

/-! Worked exercise after §1.10.6. A solution using the public interface. -/

open APulso APulso.Thread Real Toromi.SuccessorProcedure

/-- The same replay velocity, 99 extra turns at label zero and
less than 1/40 radian of discrepancy at the second marker. -/
theorem ninetyNine {b b' : ℝ → ℝ} {v : ℝ → State} {T : ℝ}
    (db : ∀ t, HasDerivAt b (b' t) t) (cb : Continuous b')
    (hv : Nine.Transverse b (b'+b) (1/2) T 4 v) :
    ∃ c c' : ℝ → ℝ, (∀ t, HasDerivAt c (c' t) t) ∧ Continuous c' ∧
    c 0 = b 0 ∧ (∀ t, 1/2 ≤ t → (c'+c) t = (b'+b) t) ∧
    Nine.Transverse c (c'+c) (1/2) T 4 v ∧
    ∀ t ∈ Set.Icc (1/2:ℝ) T, wrapped c v 0 t = wrapped b v 0 t ∧
      600 < movie c v 0 t 2 - movie b v 0 t 2 ∧
      |movie c v (π/4) t 2 - movie b v (π/4) t 2 - 2*π*70| < 1/40 := by
  obtain ⟨c,c',dc,cc,init,_,suffix,hw,gap⟩ := shift_movie db cb hv (198*π)
  refine ⟨c,c',dc,cc,init,fun t ht => (suffix t ht).2,hw,fun t ht => ?_⟩
  rw [wrapped_eq,gap 0 t ht,cos_zero,mul_one,gap (π/4) t ht,cos_pi_div_four]
  refine ⟨⟨99,by norm_num; ring⟩,by linarith [pi_gt_d2],?_⟩
  -- The identity 99² · 2 = 140² + 2 bounds the excess over 70 turns.
  have h : 0 < 99*√2-140 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]
  have u : 99*√2-140 < 1/140 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_nonneg (99*√2-140)]
  rw [show 198*π*(√2/2)-2*π*70 = π*(99*√2-140) by ring,abs_of_pos (mul_pos pi_pos h)]
  nlinarith [pi_lt_d2,mul_lt_mul_of_pos_left u pi_pos]
