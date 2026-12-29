import Toromi.LifetimeDiscount

/-! A comparison for the velocity gap alone. The proof of
`integrate_support` is adapted from Toromi.LifetimeDiscount at the
pinned revision. Copyright (c) 2026 Toromi contributors, MIT license
(see LICENSE). -/

namespace APulso.Release
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

private theorem tangent {x y : ℝ} (cap : x ≤ 2) (hy : 0 ≤ y) :
    y * exp (-y/2) ≤ exp (-x/2) * (x + (1-x/2)*(y-x)) := by
  let b := x + (1-x/2)*(y-x)
  have hb : 0 ≤ b := by unfold b; nlinarith [sq_nonneg x,mul_nonneg hy (sub_nonneg.mpr cap)]
  rw [show -y/2 = -x/2 - (y-x)/2 by ring, exp_sub]
  change y * (_ / _) ≤ _ * b
  rw [← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  have le : y ≤ b * exp ((y-x)/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp ((y-x)/2)) hb)
    unfold b
    nlinarith only [mul_nonneg (sub_nonneg.mpr cap) (sq_nonneg (y-x))]
  linarith only [mul_le_mul_of_nonneg_left le (exp_pos (-x/2)).le]

private theorem absorb {a x y z r : ℝ} (nx : 0 ≤ x) (nr : 0 ≤ r) (nz : 0 ≤ z)
    (hi : y^2 ≤ x*z) (cap : x ≤ 2) :
    (1-x/2)*(a*y+y^2/2+r-z)-a^2*x/4 ≤ r := by
  let c := 1-x/2
  have nc : 0 ≤ c := by unfold c; linarith
  have h : c*(a*y-c*z) ≤ a^2*x/4 := by
    rcases nx.eq_or_lt with eq|pos
    · rw [← eq] at hi ⊢
      simp only [c,← eq] at *
      have : y = 0 := by nlinarith
      subst y
      norm_num; exact nz
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg c),sq_nonneg (c*y-a*x/2)]
  unfold c at h nc
  linarith only [h,mul_nonneg nx nr,mul_le_mul_of_nonneg_left hi nc]

-- An upper support avoids differentiating an infinite sum of lengths.
private theorem integrate_support {a b : ℝ} (ab : a ≤ b) {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (touch : ∀ t ∈ Ico a b, ∃ (F : ℝ → ℝ) (v : ℝ),
      F t = f t ∧ (∀ s ∈ Icc t b, f s ≤ F s) ∧ HasDerivWithinAt F v (Ici t) t ∧ v ≤ g t) :
    f b ≤ f a + ∫ t in a..b, g t := by
  let G := IccExtend ab (fun r : Icc a b => g r)
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp cg).Icc_extend'
  have agree (s : ℝ) (hs : s ∈ Icc a b) : G s = g s := IccExtend_of_mem ab _ hs
  let B (s : ℝ) := f a + ∫ r in a..s, G r
  have dB (s : ℝ) : HasDerivAt B (G s) s :=
    (intervalIntegral.integral_hasDerivAt_right (cG.intervalIntegrable a s)
      cG.stronglyMeasurable.stronglyMeasurableAtFilter cG.continuousAt).const_add _
  have fence := image_le_of_liminf_slope_right_le_deriv_boundary (B := B) (B' := G)
    cf (by simp [B]) (continuous_iff_continuousAt.mpr (fun s => (dB s).continuousAt)).continuousOn
    (fun t _ => (dB t).hasDerivWithinAt) (by
      intro t ht r hr
      obtain ⟨F,v,eqt,bd,der,dle⟩ := touch t ht
      rw [agree t ⟨ht.1,ht.2.le⟩] at hr
      have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp der.Ioi_of_Ici
      apply Filter.Eventually.frequently
      filter_upwards [lim.eventually_lt_const (lt_of_le_of_lt dle hr),self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hs (gt : t < s) (ltb : s < b)
      apply lt_of_le_of_lt _ hs
      rw [slope_def_field,slope_def_field,eqt]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (bd s ⟨gt.le,ltb.le⟩) _) (sub_nonneg.mpr gt.le))
    (show b ∈ Icc a b from ⟨ab,le_rfl⟩)
  change f b ≤ f a + ∫ s in a..b, G s at fence
  rwa [intervalIntegral.integral_congr (g := g) (by rw [uIcc_of_le ab]; exact agree)] at fence

/-- The transformed initial separation and the weighted residual
pay for the transformed gap up to first contact with two. -/
theorem stopped_from {T : ℝ} (hT : 0 ≤ T) (A x y z r : ℝ → ℝ)
    (cA : ContinuousOn A (Icc 0 T)) (cx : ContinuousOn x (Icc 0 T))
    (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (cr : ContinuousOn r (Icc 0 T))
    (nn : ∀ s ∈ Icc 0 T, 0 ≤ A s ∧ 0 ≤ x s ∧ 0 ≤ y s ∧ 0 ≤ z s ∧ 0 ≤ r s)
    (interp : ∀ s ∈ Icc 0 T, y s ^ 2 ≤ x s * z s ∧ x s ≤ 2)
    (increment : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      x t + (∫ w in s..t, z w) ≤ x s + ∫ w in s..t, A w*y w+y w^2/2+r w) :
    Real.exp (-(∫ w in (0:ℝ)..T, A w ^ 2) / 4) * (x T * Real.exp (-(x T)/2)) ≤
      x 0 * Real.exp (-(x 0)/2) +
      ∫ t in (0:ℝ)..T, Real.exp (-(∫ w in (0:ℝ)..t, A w ^ 2) / 4) * r t := by
  let a := IccExtend hT (fun r : Icc 0 T => A r.val)
  have ca : Continuous a := (continuousOn_iff_continuous_domRestrict.mp cA).Icc_extend'
  have agreeA (s : ℝ) (hs : s ∈ Icc 0 T) : a s = A s := IccExtend_of_mem hT _ hs
  let p := fun t => exp (-(∫ w in (0:ℝ)..t, a w ^ 2)/4)
  have dp (s : ℝ) : HasDerivAt p (p s * (-(a s)^2/4)) s := by
    have h := ca.pow 2
    exact ((intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).neg.div_const 4).exp
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun s => (dp s).continuousAt
  let g := fun t => A t*y t+y t^2/2+r t-z t
  have cg : ContinuousOn g (Icc 0 T) := (((cA.mul cy).add ((cy.pow 2).div_const 2)).add cr).sub cz
  let G := IccExtend hT (fun s : Icc 0 T => g s)
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp cg).Icc_extend'
  have agree (s : ℝ) (hs : s ∈ Icc 0 T) : G s = g s := IccExtend_of_mem hT _ hs
  let f := fun t => p t * (x t * exp (-x t/2))
  have cf : ContinuousOn f (Icc 0 T) := cp.continuousOn.mul (cx.mul (Real.continuous_exp.comp_continuousOn (cx.neg.div_const 2)))
  have fence := integrate_support (f := f) (g := fun t => p t * r t) hT cf
    (cp.continuousOn.mul cr) (by
    intro s hs
    have mem : s ∈ Icc 0 T := ⟨hs.1,hs.2.le⟩
    obtain ⟨_,nx,_,nz,nr⟩ := nn s mem
    obtain ⟨hi,cap⟩ := interp s mem
    let c := 1-x s/2
    have nc : 0 ≤ c := by unfold c; linarith
    let X := fun t => x s + ∫ w in s..t, G w
    have dx : HasDerivAt X (g s) s := by
      rw [← agree s mem]
      exact (intervalIntegral.integral_hasDerivAt_right (cG.intervalIntegrable s s)
        cG.stronglyMeasurable.stronglyMeasurableAtFilter cG.continuousAt).const_add _
    have dom (t : ℝ) (ht : t ∈ Icc s T) : x t ≤ X t := by
      have subI : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
      have eqg : (∫ w in s..t, G w) = ∫ w in s..t, g w := intervalIntegral.integral_congr (by
        rw [uIcc_of_le ht.1]; exact fun w hw => agree w (subI hw))
      simp only [X,eqg,g]
      rw [intervalIntegral.integral_sub (f := fun w => A w*y w+y w^2/2+r w) (g := z)
        (((((cA.mul cy).add ((cy.pow 2).div_const 2)).add cr).mono subI).intervalIntegrable_of_Icc ht.1)
        ((cz.mono subI).intervalIntegrable_of_Icc ht.1)]
      linarith only [increment s t hs.1 ht.1 ht.2]
    let H := fun t => p t * (exp (-x s/2) * (x s + c*(X t-x s)))
    refine ⟨H,p s * exp (-x s/2) * (c*g s - A s^2*x s/4),?_,?_,?_,?_⟩
    · simp [H,f,X,mul_comm]
    · intro t ht
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply (tangent cap (nn t ⟨hs.1.trans ht.1,ht.2⟩).2.1).trans
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (dom t ht) _) nc)) (exp_pos _).le
    · have der := (dp s).mul ((((dx.sub_const (x s)).const_mul c).const_add (x s)).const_mul
        (exp (-x s/2)))
      apply HasDerivAt.hasDerivWithinAt
      apply der.congr_deriv
      simp only [X,intervalIntegral.integral_same,add_zero,sub_self,mul_zero,agreeA s mem]
      ring
    · rw [mul_assoc]
      have quad := absorb (a := A s) nx nr nz hi cap
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left quad (exp_pos _).le).trans
        (mul_le_of_le_one_left nr (exp_le_one_iff.mpr (by linarith)))) (exp_pos _).le)
  have eqp (t : ℝ) (ht : t ∈ Icc 0 T) :
      p t = exp (-(∫ w in (0:ℝ)..t, A w^2)/4) := by
    have eq : (∫ w in (0:ℝ)..t, a w^2) = ∫ w in (0:ℝ)..t, A w^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro w hw
      dsimp only
      rw [agreeA w ⟨hw.1,hw.2.trans ht.2⟩]
    unfold p
    rw [eq]
  simp only [f,eqp 0 ⟨le_rfl,hT⟩,intervalIntegral.integral_same,neg_zero,zero_div,
    Real.exp_zero,one_mul,eqp T ⟨hT,le_rfl⟩] at fence
  refine fence.trans (add_le_add le_rfl ?_)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  exact fun t ht => congrArg (fun u => u * r t) (eqp t ht)

/-- Up to first contact with two, the quarter power of the reference
discount pays for the transformed gap. -/
theorem stopped {T : ℝ} (hT : 0 ≤ T) (A x y z r : ℝ → ℝ)
    (cA : ContinuousOn A (Icc 0 T)) (cx : ContinuousOn x (Icc 0 T))
    (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (cr : ContinuousOn r (Icc 0 T))
    (nn : ∀ s ∈ Icc 0 T, 0 ≤ A s ∧ 0 ≤ x s ∧ 0 ≤ y s ∧ 0 ≤ z s ∧ 0 ≤ r s)
    (interp : ∀ s ∈ Icc 0 T, y s ^ 2 ≤ x s * z s ∧ x s ≤ 2)
    (increment : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      x t + (∫ w in s..t, z w) ≤ x s + ∫ w in s..t, A w*y w+y w^2/2+r w)
    (init : x 0 = 0) :
    Real.exp (-(∫ w in (0:ℝ)..T, A w ^ 2) / 4) * (x T * Real.exp (-(x T)/2)) ≤
      ∫ t in (0:ℝ)..T, Real.exp (-(∫ w in (0:ℝ)..t, A w ^ 2) / 4) * r t := by
  simpa only [init,zero_mul,zero_add] using
    stopped_from hT A x y z r cA cx cy cz cr nn interp increment

end
end APulso.Release
