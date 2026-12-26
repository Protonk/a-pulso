import APulso.ReturnSignal

/-! The second sideband retains a different time integral of the direct
response. The heat factor gives later times greater weight. -/

namespace APulso.Nine
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set MeasureTheory DrivenRows
noncomputable section

variable {u : ℝ → State} {a g : ℝ → ℝ} {s H ε : ℝ}

private theorem side_input_error (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) (ca : Continuous a) :
    |neighborSum u a ε 2 H - response 2 s H (input a s)| ≤ 2 * feedbackCost a ε s H := by
  have near := row_accuracy base hu jump ne st small ca 1 (Or.inl rfl)
  have far := change_error base hu jump ne st small (by unfold input; fun_prop) 3
  rw [show direction 3 = 0 by norm_num [direction], smul_zero, sub_zero] at far
  have farIm := (Complex.abs_im_le_norm _).trans far
  rw [neighborSum, show (2-1 : ℤ) = 1 by decide, show (2+1 : ℤ) = 3 by decide, abs_le]
  constructor <;> linarith only [(abs_le.mp near).1, (abs_le.mp near).2,
    (abs_le.mp farIm).1, (abs_le.mp farIm).2]

/-- At y-frequency two, the quadratic response integrates the same
direct signal as at frequency zero, now with the damping factor exp(4(t−H)).
The error covers all transport from both neighboring rows. -/
theorem side_accuracy (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) (ca : Continuous a) :
    |-2 * (row (u H) 2 - row (ux a H) 2).re / ε^2 -
      Real.exp (-(H-s)) * (∫ t in s..H, Real.exp (4*(t-H)) * response 2 s t (input a s))| ≤
      2 * (H-s) * feedbackCost a ε s H := by
  have cb : Continuous (input a s) := by unfold input; fun_prop
  have cp : Continuous (fun t => Real.exp (4*(t-H))) := by fun_prop
  have left : ContinuousOn (fun t => Real.exp (4*(t-H)) * neighborSum u a ε 2 t) (Icc s H) :=
    cp.continuousOn.mul (neighbors_cont base hu ε 2)
  have right : Continuous (fun t => Real.exp (4*(t-H)) * response 2 s t (input a s)) :=
    cp.mul (response_continuous 2 s cb)
  rw [neighbor_identity base hu jump ne st,
    show ((2:ℤ):ℝ)^2 = 4 by norm_num, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans
  rw [← intervalIntegral.integral_sub (left.intervalIntegrable_of_Icc st)
    (right.intervalIntegrable _ _), ← Real.norm_eq_abs, mul_right_comm,
    ← abs_of_nonneg (sub_nonneg.mpr st)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le st]
  intro t ht
  have hx : t ∈ Icc s H := ⟨ht.1.le,ht.2⟩
  have sub := (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 s) (abs_nonneg ε)).trans_lt small
  have bound := side_input_error (base.restrict le_rfl hx.2) (hu.restrict le_rfl hx.2)
    jump ne hx.1 sub ca
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (by linarith [hx.2]))).trans (bound.trans
      (mul_le_mul_of_nonneg_left (feedbackCost_mono ca small hx) (by norm_num)))

end
end APulso.Nine
