import APulso.PathFixed

/-! On a full finite interval use the heat response at a chosen rate K.
The integral of K times the heat kernel is strictly less than one.
This gives a single fixed point argument for arbitrarily steep drifts. -/

namespace APulso
open Set Real DrivenRows
noncomputable section

variable {s H K : ℝ}

/-- Lipschitz gain of a scalar heat response, retaining the finite-time
discount at the right endpoint. -/
theorem DrivenRows.response_gain {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    {d t : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ K) (ht : t ∈ Icc s H)
    (gap : ∀ u ∈ Icc s H, |f u - g u| ≤ K*d) :
    |response K s t f - response K s t g| ≤ (1-exp (K*(s-H))) * d := by
  let w (u : ℝ) := exp (K*(u-t))
  have cw : Continuous w := by unfold w; fun_prop
  have exactMass : (∫ u in s..t, w u * (K*d)) = (1-exp (K*(s-t))) * d := by
    have dw (u : ℝ) : HasDerivAt (fun x => w x * d) (w u * (K*d)) u := by
      apply ((((hasDerivAt_id' u).sub_const t).const_mul K).exp.mul_const d).congr_deriv
      unfold w; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => dw u)
      ((cw.mul continuous_const).intervalIntegrable s t)]
    simp only [w, sub_self, mul_zero, Real.exp_zero]
    ring
  change |(∫ x in s..t, (w*f) x) - (∫ x in s..t, (w*g) x)| ≤ _
  rw [← intervalIntegral.integral_sub ((cw.mul cf).intervalIntegrable s t)
    ((cw.mul cg).intervalIntegrable s t), ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  apply le_trans _ (exactMass.le.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.2 _) hk)) _) hd))
  apply intervalIntegral.integral_mono_on ht.1
    (((cw.mul cf).sub (cw.mul cg)).norm.intervalIntegrable s t)
    ((cw.mul continuous_const).intervalIntegrable s t)
  intro u hu
  change ‖w u * f u - w u * g u‖ ≤ _
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < w u from exp_pos _)]
  exact mul_le_mul_of_nonneg_left (gap u ⟨hu.1,hu.2.trans ht.2⟩) (exp_pos _).le

/-- For a decreasing Lipschitz drift D choose K so that D + K id
has Lipschitz constant at most K. Zero initial data are not required. -/
theorem damped_solution {f r : ℝ → ℝ} (st : s ≤ H) (hk : 0 ≤ K)
    (cf : Continuous f) (cr : Continuous r) (c : ℝ)
    (lip : ∀ u v : ℝ, |(K*u+f u) - (K*v+f v)| ≤ K*|u-v|) :
    ∃ a : ℝ → ℝ, Continuous a ∧ a s = c ∧
      ∀ t ∈ Icc s H, HasDerivAt a (f (a t) + r t) t := by
  let b (x : ℝ → ℝ) (t : ℝ) := K*x t + f (x t) + r t
  let y x t := exp (K*(s-t))*c + response K s t (b x)
  have cb {x : ℝ → ℝ} (cx : Continuous x) : Continuous (b x) := by unfold b; fun_prop
  have cy {x : ℝ → ℝ} (cx : Continuous x) : Continuous (y x) :=
    Continuous.add (by fun_prop) (response_continuous _ _ (cb cx))
  have k0 : 0 ≤ 1-exp (K*(s-H)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr st)))
  obtain ⟨x,_,cx,⟨_,rfl⟩,eq⟩ := path_fixed st k0 (sub_lt_self _ (exp_pos _))
    (fun x z => Continuous x ∧ z = y x)
    (fun x cx => ⟨_,(cy cx).continuousOn,cx,rfl⟩) (by
      rintro x z _ _ ⟨cx,rfl⟩ ⟨cz,rfl⟩ d hd hx t ht
      simp only [y,add_sub_add_left_eq_sub]
      apply response_gain (cb cx) (cb cz) hd hk ht
      intro u hu
      simp only [b,add_sub_add_right_eq_sub]
      exact (lip _ _).trans (mul_le_mul_of_nonneg_left (hx u hu) hk))
  refine ⟨_,cy cx,by simp [y,response],?_⟩
  intro t ht
  apply (((((hasDerivAt_id' t).const_sub s).const_mul K).exp.mul_const c).add
    (response_deriv K s (cb cx) t)).congr_deriv
  rw [← eq ht]
  have xt : x t = exp (K*(s-t))*c + response K s t (b x) := eq ht
  dsimp [b]
  linear_combination K * xt

end
end APulso
