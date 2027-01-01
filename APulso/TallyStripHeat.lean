import APulso.TallyStripBalance

/-! Account for heat throughout a descent by an integrating factor
that is at most one and equals one at the stopping date. -/

namespace APulso.CutFlow
open Set MeasureTheory
noncomputable section

theorem strip_heat {x y k : ℝ} {e d J : ℝ → ℝ} (xy : x ≤ y) (kn : 0 ≤ k)
    (ce : ContinuousOn e (Icc x y)) (cd : ContinuousOn d (Icc x y))
    (diff : ∀ q ∈ Ioo x y, HasDerivWithinAt e (d q) (Ioi q) q)
    (int : IntervalIntegrable J volume x y) (nn : ∀ q, 0 ≤ J q)
    (pay : ∀ q ∈ Ioo x y, -(d q + k * e q) ≤ J q) :
    Real.exp (-k * (y-x)) * e x - e y ≤ ∫ q in x..y, J q := by
  let w q := Real.exp (k * (q-y))
  have cw : ContinuousOn w (Icc x y) := by unfold w; fun_prop
  have der (q) (hq : q ∈ Ioo x y) : HasDerivWithinAt (fun z => -(w z * e z))
      (w q * -(d q + k * e q)) (Ioi q) q := by
    have dw := (((hasDerivAt_id' q).sub_const y).const_mul k).exp
    exact ((dw.hasDerivWithinAt.mul (diff q hq)).neg).congr_deriv (by dsimp [w]; ring)
  have iw : IntervalIntegrable (fun q => w q * -(d q + k * e q)) volume x y :=
    (cw.mul (cd.add (ce.const_mul k)).neg).intervalIntegrable_of_Icc xy
  have inc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le xy (cw.mul ce).neg der iw
  have le := intervalIntegral.integral_mono_on_of_le_Ioo xy iw int (fun q hq => by
    refine (mul_le_mul_of_nonneg_left (pay q hq) (Real.exp_pos _).le).trans ?_
    exact mul_le_of_le_one_left (nn q)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos kn (sub_nonpos.mpr hq.2.le))))
  rw [inc] at le
  simp only [Pi.neg_apply,Pi.mul_apply,w,sub_self,mul_zero,Real.exp_zero,one_mul,
    show k * (x-y) = -k * (y-x) by ring] at le
  linarith only [le]

end
end APulso.CutFlow
