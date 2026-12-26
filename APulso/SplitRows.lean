import APulso.CurrentReturn
import APulso.CurrentWindow
import APulso.CurrentDecay

/-! A sufficiently small sine wind keeps each leading block of the
evolution injective, uniformly in the block size and the elapsed time.
The separate bound for the constant input survives as time tends to
infinity after rescaling by the longitudinal heat decay. -/

namespace APulso.Slice.Current
open Real
noncomputable section

variable {z : ℤ → ℝ → ℂ} {r t : ℝ} {N : ℕ}

/-- An input supported on the first rows is determined by those same
rows at a single later time. Higher rows at that time are unrestricted. -/
theorem split_zero (hz : Current z (sineWind r) 1) (small : |r| < 1/4) (ht : 0 ≤ t)
    (high : ∀ j : ℤ, N < j.natAbs → z j 0 = 0)
    (low : ∀ j : ℤ, j.natAbs ≤ N → z j t = 0) (j : ℤ) : z j 0 = 0 := by
  rcases le_or_gt j.natAbs N with hj | hj
  · have h : mass (sineWind r) < 1/2 := by rw [mass_sineWind]; linarith only [small]
    have e := hz.across_gap ht low (C := 0) (fun i hi => by simp [high i hi]) h
      (le_add_of_nonneg_left (by positivity)) j hj
    rw [mul_zero] at e
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left e (sub_pos.mpr h))
  exact high j hj

/-- A constant imaginary input supplies a nonvanishing reference
reading even at the infinite endpoint of the rescaled experiment. -/
theorem pivot_bound (hz : Current z (sineWind r) 1) (small : |r| < 1/4)
    (init : ∀ j : ℤ, z j 0 = if j = 0 then Complex.I else 0) (ht : 0 ≤ t) :
    1 - 4*|r| ≤ exp t * (z 0 t).im := by
  have zero : sineWind r 0 = 0 := by simp [sineWind]
  have sm : mass (sineWind r) ≤ 1/2 := by rw [mass_sineWind]; linarith only [small]
  have cap (j : ℤ) : ‖z j 0‖ ≤ 1 := by rw [init]; split <;> simp
  have e := hz.heat_decay zero ht (show (0:ℝ) ≤ 2*1 by norm_num)
    (fun i s hs => hz.decay zero sm cap i hs.1) 0
  have lo := (abs_le.mp ((Complex.abs_im_le_norm _).trans e)).1
  simp only [init,if_true,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
    damp,neg_mul,one_mul,Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,mass_sineWind] at lo
  have h := mul_le_mul_of_nonneg_left lo (exp_pos t).le
  rw [mul_neg,mul_left_comm (exp t),mul_sub,exp_neg,mul_inv_cancel₀ (exp_pos _).ne'] at h
  linarith only [h]

end
end APulso.Slice.Current
