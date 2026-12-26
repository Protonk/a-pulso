import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! One-sided bounds on an attained interval. With both its value and
its slope zero at each end, a signal admits a two-sided estimate from
just a lower bound on its second derivative. -/

namespace APulso
open Set
noncomputable section

variable {s H K : ℝ} {f g h : ℝ → ℝ}

private theorem ordered {u v u' v' : ℝ → ℝ}
    (cu : ContinuousOn u (Icc s H)) (cv : ContinuousOn v (Icc s H))
    (du : ∀ t ∈ Ico s H, HasDerivWithinAt u (u' t) (Ici t) t)
    (dv : ∀ t ∈ Ico s H, HasDerivWithinAt v (v' t) (Ici t) t)
    (ineq : ∀ t ∈ Ico s H, u' t ≤ v' t) (st : s ≤ H) :
    u H - u s ≤ v H - v s := by
  have w := image_le_of_deriv_right_le_deriv_boundary
    (f' := u') (B' := v') cu du (B := fun t => v t - (v s - u s))
    (by linarith) (cv.sub continuousOn_const)
    (fun t ht => (dv t ht).sub_const _) ineq (right_mem_Icc.mpr st)
  linarith

/-- A lower supporting parabola follows from a bound on the right
second derivative, including when the point of contact is on the boundary. -/
theorem supporting_parabola (cf : ContinuousOn f (Icc s H)) (cg : ContinuousOn g (Icc s H))
    (df : ∀ t ∈ Ico s H, HasDerivWithinAt f (g t) (Ici t) t)
    (dg : ∀ t ∈ Ico s H, HasDerivWithinAt g (h t) (Ici t) t)
    (curv : ∀ t ∈ Ico s H, -K ≤ h t)
    {x y : ℝ} (hx : x ∈ Icc s H) (hy : y ∈ Icc s H) :
    f x + g x * (y-x) - K/2 * (y-x)^2 ≤ f y := by
  let l (t : ℝ) := g x - K * (t-x)
  let p (t : ℝ) := g x * (t-x) - K/2 * (t-x)^2
  have cl : Continuous l := by unfold l; fun_prop
  have cp : Continuous p := by unfold p; fun_prop
  have dl (t : ℝ) : HasDerivAt l (-K) t := by
    simpa [l] using ((((hasDerivAt_id' t).sub_const x).const_mul K).const_sub (g x))
  have dp (t : ℝ) : HasDerivAt p (l t) t := by
    have d := (hasDerivAt_id' t).sub_const x
    apply ((d.const_mul (g x)).sub ((d.fun_pow 2).const_mul (K/2))).congr_deriv
    simp only [l, Nat.cast_ofNat, Nat.reduceSub]
    ring
  have grd (u v : ℝ) (hu : s ≤ u) (huv : u ≤ v) (hv : v ≤ H) :
      l v - l u ≤ g v - g u := by
    have sub : Ico u v ⊆ Ico s H := Ico_subset_Ico hu hv
    exact ordered (u' := fun _ => -K) (v' := h) cl.continuousOn
      (cg.mono (Icc_subset_Icc hu hv)) (fun t _ => (dl t).hasDerivWithinAt)
      (fun t ht => dg t (sub ht)) (fun t ht => curv t (sub ht)) huv
  rcases le_total x y with hxy | hyx
  · have sub : Ico x y ⊆ Ico s H := Ico_subset_Ico hx.1 hy.2
    have w := ordered (u' := l) (v' := g) cp.continuousOn
      (cf.mono (Icc_subset_Icc hx.1 hy.2)) (fun t _ => (dp t).hasDerivWithinAt)
      (fun t ht => df t (sub ht)) (fun t ht => by
        have v := grd x t hx.1 ht.1 (sub ht).2.le
        simp only [l] at v ⊢
        linarith) hxy
    unfold p at w
    linarith
  have sub : Ico y x ⊆ Ico s H := Ico_subset_Ico hy.1 hx.2
  have w := ordered (u' := g) (v' := l) (cf.mono (Icc_subset_Icc hy.1 hx.2))
    cp.continuousOn (fun t ht => df t (sub ht)) (fun t _ => (dp t).hasDerivWithinAt)
    (fun t ht => by
      have v := grd t x (sub ht).1 ht.2.le hx.2
      simp only [l] at v ⊢
      linarith) hyx
  unfold p at w
  linarith

/-- With clamped ends the same one-sided curvature controls excursions
of either sign, with the standard one-eighth constant. -/
theorem clamped_bound (cf : ContinuousOn f (Icc s H)) (cg : ContinuousOn g (Icc s H))
    (df : ∀ t ∈ Ico s H, HasDerivWithinAt f (g t) (Ici t) t)
    (dg : ∀ t ∈ Ico s H, HasDerivWithinAt g (h t) (Ici t) t)
    (curv : ∀ t ∈ Ico s H, -K ≤ h t) (nn : 0 ≤ K)
    (fs : f s = 0) (fh : f H = 0) (gs : g s = 0) (gh : g H = 0)
    {x : ℝ} (hx : x ∈ Icc s H) :
    |f x| ≤ K * (H-s)^2/8 := by
  have st := hx.1.trans hx.2
  have l := left_mem_Icc.mpr st
  have r := right_mem_Icc.mpr st
  have sup := fun {u v : ℝ} (hu : u ∈ Icc s H) (hv : v ∈ Icc s H) =>
    supporting_parabola cf cg df dg curv hu hv
  rw [abs_le]
  constructor
  · rcases le_total (x-s) (H-x) with left | right
    · have v := sup l hx
      rw [fs,gs] at v
      have sm := pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (by linarith : x-s ≤ (H-s)/2) 2
      linarith only [v,mul_le_mul_of_nonneg_left sm nn]
    have v := sup r hx
    rw [fh,gh] at v
    have sm := pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith : H-x ≤ (H-s)/2) 2
    linarith only [v,mul_le_mul_of_nonneg_left sm nn]
  have a := sup hx l
  have b := sup hx r
  rw [fs] at a
  rw [fh] at b
  rcases st.eq_or_lt with eq | lt
  · have e : x = s := by linarith [hx.1,hx.2]
    rw [e,fs,eq]
    simp
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hx.1),
    mul_nonneg (mul_nonneg nn (sub_nonneg.mpr st)) (sq_nonneg (H+s-2*x))]

/-- A damped row starting at zero stays below the stationary barrier. -/
theorem heat_barrier {R : ℝ} (cf : ContinuousOn f (Icc s H))
    (df : ∀ t ∈ Ico s H, HasDerivWithinAt f (g t) (Ici t) t)
    (bound : ∀ t ∈ Ico s H, |g t + R*f t| ≤ K)
    (start : f s = 0) (pos : 0 < R) (nn : 0 ≤ K)
    {x : ℝ} (hx : x ∈ Icc s H) : R * |f x| ≤ K := by
  by_contra! bad
  obtain ⟨p,lo,hi⟩ := exists_between bad
  have pp := nn.trans lo.le
  have u := image_le_of_deriv_right_lt_deriv_boundary
    (B := fun _ => p/R) (B' := fun _ => 0) cf df (by rw [start]; exact div_nonneg pp pos.le)
    (fun t => hasDerivAt_const t _) (fun t ht eq => by
      have b := (abs_le.mp (bound t ht)).2
      rw [eq,mul_div_cancel₀ _ pos.ne'] at b
      linarith) hx
  have l := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun t => -f t) (f' := fun t => -g t) (B := fun _ => p/R) (B' := fun _ => 0)
    cf.neg (fun t ht => (df t ht).neg) (by simp only [start,neg_zero]; exact div_nonneg pp pos.le)
    (fun t => hasDerivAt_const t _) (fun t ht eq => by
      have b := (abs_le.mp (bound t ht)).1
      have q : R * (-f t) = p := by rw [eq,mul_div_cancel₀ _ pos.ne']
      linarith) hx
  have hv := (le_div_iff₀ pos).mp (abs_le.mpr ⟨neg_le.mp l,u⟩)
  linarith

end
end APulso
