import APulso.DisjointProfiles

/-! A fixed transverse sine sees the sign of the second differentiated cap. -/

namespace APulso.Slice.CircleData
open AddCircle MeasureTheory Real
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

private theorem cosine (y : ℝ) :
    (fourier (-1) (y : AddCircle (2*π))).re = cos y := by
  rw [fourier_coe_apply]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [show 2 * (π:ℂ) * Complex.I * ((-1:ℤ):ℂ) * y / ((2*π:ℝ):ℂ) =
      -(y:ℂ)*Complex.I by push_cast; field_simp]
  simp [Complex.exp_re]

theorem cap_first : ((cap (-1)).coeff 1).re < 0 := by
  let w : RingMap := fourier (-1) * (cap (-1)).circle
  have cw : Continuous (fun x => -(w x).re) := (Complex.continuous_re.comp w.continuous).neg
  have e (y : ℝ) (hy : y ∈ Set.Ioc 0 (0+2*π)) :
      (w (y : AddCircle (2*π))).re = cos y * expNegInvGlue (-1 * cos y - 1/2) := by
    change (fourier (-1) (y : AddCircle (2*π)) *
      liftIoc (2*π) 0 (cap (-1)).val ↑y).re = _
    rw [liftIoc_coe_apply hy,Complex.mul_re,cosine]
    simp [cap]
  have nn : 0 ≤ fun x => -(w x).re := by
    intro x
    let y := equivIoc (2*π) 0 x
    have coe : (y.val : AddCircle (2*π)) = x := (equivIoc (2*π) 0).symm_apply_apply x
    change 0 ≤ -(w x).re
    rw [← coe,e _ y.prop]
    by_cases neg : cos y.val ≤ 0
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg neg (expNegInvGlue.nonneg _))
    rw [expNegInvGlue.zero_of_nonpos (by linarith),mul_zero,neg_zero]
  have pos : -(w (π : AddCircle (2*π))).re ≠ 0 := by
    rw [e π ⟨pi_pos,by linarith [pi_pos]⟩,cos_pi]
    have h := expNegInvGlue.pos_of_pos (show 0 < -1 * (-1:ℝ) - 1/2 by norm_num)
    linarith
  have int : Integrable w haarAddCircle :=
    w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have good := integral_pos_of_integrable_nonneg_nonzero cw int.re.neg nn pos
  rw [integral_neg,neg_pos] at good
  change Complex.reCLM (∫ x, w x ∂haarAddCircle) < 0
  rw [← Complex.reCLM.integral_comp_comm int]
  exact good

theorem sense : (grad (cap (-1)).coeff 1).im < 0 := by simpa [grad] using cap_first

end
end APulso.Slice.CircleData
