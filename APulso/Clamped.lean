import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! One-sided curvature bounds on an attained interval. Clamped ends
give a two-sided excursion estimate. If the bound scales with the
excursion on every prefix, a signal starting flat at zero has a sign
test without any assumption on its final slope. -/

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

/-- A one-sided curvature bound puts a cap on a positive excursion
between two nonpositive values. Neither endpoint slope is needed. -/
theorem chord_bound (cf : ContinuousOn f (Icc s H)) (cg : ContinuousOn g (Icc s H))
    (df : ∀ t ∈ Ico s H, HasDerivWithinAt f (g t) (Ici t) t)
    (dg : ∀ t ∈ Ico s H, HasDerivWithinAt g (h t) (Ici t) t)
    (curv : ∀ t ∈ Ico s H, -K ≤ h t) (nn : 0 ≤ K)
    (fs : f s ≤ 0) (fh : f H ≤ 0) {x : ℝ} (hx : x ∈ Icc s H) :
    f x ≤ K * (H-s)^2/8 := by
  have st := hx.1.trans hx.2
  have a := (supporting_parabola cf cg df dg curv hx (left_mem_Icc.mpr st)).trans fs
  have b := (supporting_parabola cf cg df dg curv hx (right_mem_Icc.mpr st)).trans fh
  rcases st.eq_or_lt with eq | lt
  · have e : x = s := by linarith [hx.1,hx.2]
    rw [e,eq]
    simpa using fh
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hx.1),
    mul_nonneg (mul_nonneg nn (sub_nonneg.mpr st)) (sq_nonneg (H+s-2*x))]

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
  exact chord_bound cf cg df dg curv nn fs.le fh.le hx

/-- Starting with nonnegative value and slope, a drop to at most -M
under a curvature floor of -K M takes a distance bounded independently
of M and of the length of the interval. -/
theorem negative_peak_distance {u x M : ℝ}
    (cf : ContinuousOn f (Icc s H)) (cg : ContinuousOn g (Icc s H))
    (df : ∀ t ∈ Ico s H, HasDerivWithinAt f (g t) (Ici t) t)
    (dg : ∀ t ∈ Ico s H, HasDerivWithinAt g (h t) (Ici t) t)
    (curv : ∀ t ∈ Ico s H, -(K*M) ≤ h t) (pos : 0 < M)
    (hx : x ∈ Icc s H) (drop : f x ≤ -M)
    (hu : u ∈ Icc s x) (fu : 0 ≤ f u) (gu : 0 ≤ g u) :
    2 ≤ K * (x-u)^2 := by
  have low := supporting_parabola cf cg df dg curv
    (show u ∈ Icc s H from ⟨hu.1,hu.2.trans hx.2⟩) hx
  apply le_of_mul_le_mul_left _ pos
  linarith only [low,drop,fu,mul_nonneg gu (sub_nonneg.mpr hu.2)]

/-- Suppose the lower curvature bound on each prefix scales with the
largest excursion so far. Starting at rest at zero, the signal must be
strictly positive at the end unless it vanishes on the whole interval.
The factor eight comes from the chord on a full interval and the tangent
on a half interval. -/
theorem zero_of_prefix_curvature
    (cf : ContinuousOn f (Icc s H)) (cg : ContinuousOn g (Icc s H))
    (df : ∀ t ∈ Ico s H, HasDerivWithinAt f (g t) (Ici t) t)
    (dg : ∀ t ∈ Ico s H, HasDerivWithinAt g (h t) (Ici t) t)
    (curv : ∀ b ∈ Icc s H, ∀ M : ℝ, 0 ≤ M → (∀ t ∈ Icc s b, |f t| ≤ M) →
      ∀ t ∈ Ico s b, -(K*M) ≤ h t)
    (nn : 0 ≤ K) (st : s < H) (short : K*(H-s)^2 < 8)
    (fs : f s = 0) (gs : g s = 0) (fh : f H ≤ 0) : ∀ t ∈ Icc s H, f t = 0 := by
  -- Any nontrivial prefix ending at or below zero has a negative
  -- absolute peak. It takes more than half the full interval to reach
  -- that peak from any nonnegative value with nonnegative slope.
  have loss (b : ℝ) (hb : b ∈ Icc s H) (endval : f b ≤ 0)
      (move : ∃ t ∈ Icc s b, f t ≠ 0) :
      ∃ x ∈ Icc s b, f x < 0 ∧ ∀ u ∈ Icc s x, 0 ≤ f u → 0 ≤ g u → (H-s)/2 < x-u := by
    have cc : Icc s b ⊆ Icc s H := Icc_subset_Icc_right hb.2
    have co : Ico s b ⊆ Ico s H := Ico_subset_Ico le_rfl hb.2
    obtain ⟨x,hx,peak⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.1)
      (cf.abs.mono cc)
    let M := |f x|
    have cap (t : ℝ) (ht : t ∈ Icc s b) : |f t| ≤ M := peak ht
    obtain ⟨t,ht,ne⟩ := move
    have pos : 0 < M := (abs_pos.mpr ne).trans_le (cap _ ht)
    have lower := curv b hb M pos.le cap
    have small : K*M*(H-s)^2/8 < M := by
      linarith only [mul_lt_mul_of_pos_right short pos]
    have neg : f x < 0 := by
      by_contra! nonneg
      have chord := chord_bound (cf.mono cc) (cg.mono cc)
        (fun t ht => df t (co ht)) (fun t ht => dg t (co ht)) lower
        (mul_nonneg nn pos.le) fs.le endval hx
      have sq := pow_le_pow_left₀ (sub_nonneg.mpr hb.1) (show b-s ≤ H-s by linarith [hb.2]) 2
      have eq : M = f x := abs_of_nonneg nonneg
      linarith only [eq,small,chord,mul_le_mul_of_nonneg_left sq (mul_nonneg nn pos.le)]
    refine ⟨x,hx,neg,?_⟩
    intro u hu fu gu
    have gap := negative_peak_distance (cf.mono cc) (cg.mono cc)
      (fun t ht => df t (co ht)) (fun t ht => dg t (co ht)) lower pos hx
      (by simp [M,abs_of_neg neg]) hu fu gu
    by_contra! near
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr hu.2) near 2
    linarith only [gap,short,mul_le_mul_of_nonneg_left sq nn]
  let c := (s+H)/2
  have sc : s < c := by unfold c; linarith
  have ch : c ≤ H := by unfold c; linarith
  have firstHalf : 0 ≤ f c := by
    by_contra! neg
    obtain ⟨x,hx,_,gap⟩ := loss c ⟨sc.le,ch⟩ neg.le ⟨c,right_mem_Icc.mpr sc.le,neg.ne⟩
    have := gap s (left_mem_Icc.mpr hx.1) fs.ge gs.ge
    unfold c at hx
    linarith [hx.2]
  -- Take the first nonpositive value at or after the midpoint.
  have compact : IsCompact (Icc c H ∩ f ⁻¹' Iic 0) :=
    (cf.mono (Icc_subset_Icc_left sc.le)).lowerSemicontinuousOn.isCompact_inter_preimage_Iic
      isCompact_Icc 0
  obtain ⟨b,first⟩ := compact.exists_isLeast ⟨H,right_mem_Icc.mpr ch,fh⟩
  have cb := first.1.1
  have flat (t : ℝ) (ht : t ∈ Icc s c) : f t = 0 := by
    by_contra ne
    obtain ⟨x,hx,neg,gap⟩ := loss b ⟨sc.le.trans cb.1,cb.2⟩ first.1.2
      ⟨t,⟨ht.1,ht.2.trans cb.1⟩,ne⟩
    have := gap s (left_mem_Icc.mpr hx.1) fs.ge gs.ge
    have cx : c ≤ x := by unfold c; linarith
    have xh := hx.2.trans cb.2
    obtain ⟨y,hy,eq⟩ := intermediate_value_Icc' cx (cf.mono (Icc_subset_Icc sc.le xh))
      ⟨neg.le,firstHalf⟩
    have by' : b ≤ y := first.2 ⟨⟨hy.1,hy.2.trans xh⟩,eq.le⟩
    rw [le_antisymm hy.2 (hx.2.trans by')] at eq
    exact neg.ne eq
  have fc := flat c (right_mem_Icc.mpr sc.le)
  have gc : 0 ≤ g c := by
    have cc : Icc s c ⊆ Icc s H := Icc_subset_Icc_right ch
    have co : Ico s c ⊆ Ico s H := Ico_subset_Ico le_rfl ch
    have low := supporting_parabola (cf.mono cc) (cg.mono cc)
      (fun t ht => df t (co ht)) (fun t ht => dg t (co ht))
      (curv c ⟨sc.le,ch⟩ 0 le_rfl (by intro t ht; simp [flat t ht]))
      (right_mem_Icc.mpr sc.le) (left_mem_Icc.mpr sc.le)
    rw [fs,fc] at low
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr sc)
    linarith only [low]
  intro t ht
  by_contra ne
  obtain ⟨x,hx,_,gap⟩ := loss H (right_mem_Icc.mpr st.le) fh ⟨t,ht,ne⟩
  have := gap s (left_mem_Icc.mpr hx.1) fs.ge gs.ge
  have cx : c ≤ x := by unfold c; linarith
  have far := gap c ⟨sc.le,cx⟩ fc.ge gc
  unfold c at far
  linarith [hx.2]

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
