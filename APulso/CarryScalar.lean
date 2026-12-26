import APulso.LossFeedback

/-! A bounded additive perturbation of a scalar equation with antitone
drift changes the solution by at most the bound times elapsed time.
The perturbation only has to be specified at each point of the law. -/

namespace APulso.Feedback
open Toromi.GlobalControl Set Nine
noncomputable section

variable {s H t δ : ℝ} {x y : ℝ → ℝ}

/-- Integrate the squared excess over the moving barrier. Only the
derivative on the side above the barrier needs to be bounded. -/
private theorem upper_barrier {w : ℝ → ℝ} (hδ : 0 ≤ δ)
    (cw : ContinuousOn w (Icc s H)) (start : w s = 0)
    (law : ∀ u ∈ Ico s H, ∃ d : ℝ,
      HasDerivWithinAt w d (Ici u) u ∧ (0 < w u → d ≤ δ))
    (ht : t ∈ Icc s H) : w t ≤ δ * (t-s) := by
  let z (u : ℝ) := w u - δ * (u-s)
  have cz : ContinuousOn z (Icc s t) :=
    (cw.mono (Icc_subset_Icc_right ht.2)).sub (by fun_prop)
  have cp : Continuous (fun r : ℝ => (max 0 r)^2) :=
    continuous_iff_continuousAt.mpr (fun r => (square_pos_part r).continuousAt)
  have dec := integrate_upper (f := fun r => (max 0 (z r))^2) (g := fun _ => 0)
    ht.1 (cp.comp_continuousOn cz) continuousOn_const (by
      intro u hu
      obtain ⟨d,du,bound⟩ := law u ⟨hu.1,hu.2.trans_le ht.2⟩
      have dz : HasDerivWithinAt z (d-δ) (Ici u) u := by
        apply (du.sub (((hasDerivAt_id' u).sub_const s).const_mul δ).hasDerivWithinAt).congr_deriv
        rw [mul_one]
      refine ⟨_,(square_pos_part (z u)).comp_hasDerivWithinAt u dz,?_⟩
      rcases le_or_gt (z u) 0 with h|h
      · simp [max_eq_left h]
      have pos : 0 < w u := (mul_nonneg hδ (sub_nonneg.mpr hu.1)).trans_lt (sub_pos.mp h)
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (le_max_left _ _)) (sub_nonpos.mpr (bound pos)))
  have init : z s = 0 := by simp [z,start]
  have nonpos : (max 0 (z t))^2 ≤ 0 := by simpa [init] using dec
  have endpt := sq_eq_zero_iff.mp (le_antisymm nonpos (sq_nonneg _))
  exact sub_nonpos.mp ((le_max_right _ _).trans endpt.le)

/-- Antitonicity of the drift absorbs the drift discrepancy for either
sign of the error. No Lipschitz estimate or error continuity is needed. -/
theorem antitone_comparison {b : ℝ → ℝ} (ant : Antitone b) (hδ : 0 ≤ δ)
    (cx : ContinuousOn x (Icc s H)) (cy : ContinuousOn y (Icc s H))
    (start : y s = x s)
    (dxy : ∀ u ∈ Ico s H, ∃ f g : ℝ, HasDerivWithinAt x (b (x u) + f) (Ici u) u ∧
      HasDerivWithinAt y (b (y u) + g) (Ici u) u ∧ |g-f| ≤ δ)
    (ht : t ∈ Icc s H) : |y t - x t| ≤ δ * (t-s) := by
  rw [abs_sub_le_iff]
  constructor
  · apply upper_barrier hδ (cy.sub cx) (sub_eq_zero.mpr start) _ ht
    intro u hu
    obtain ⟨f,g,dx,dy,h⟩ := dxy u hu
    refine ⟨_,dy.sub dx,fun pos => ?_⟩
    linarith only [ant (sub_pos.mp pos).le, (abs_le.mp h).2]
  · apply upper_barrier hδ (cx.sub cy) (sub_eq_zero.mpr start.symm) _ ht
    intro u hu
    obtain ⟨f,g,dx,dy,h⟩ := dxy u hu
    refine ⟨_,dx.sub dy,fun pos => ?_⟩
    linarith only [ant (sub_pos.mp pos).le, (abs_le.mp h).1]

theorem drift_antitone : Antitone drift := fun _ _ h =>
  mul_le_mul_of_nonneg_left
    (sub_le_sub (Real.sqrt_le_sqrt (neg_le_neg h)) (Real.sqrt_le_sqrt h)) (by norm_num)

theorem drift_comparison (hδ : 0 ≤ δ)
    (cx : ContinuousOn x (Icc s H)) (cy : ContinuousOn y (Icc s H))
    (start : y s = x s)
    (dxy : ∀ u ∈ Ico s H, ∃ f g : ℝ, HasDerivWithinAt x (drift (x u) + f) (Ici u) u ∧
      HasDerivWithinAt y (drift (y u) + g) (Ici u) u ∧ |g-f| ≤ δ)
    (ht : t ∈ Icc s H) : |y t - x t| ≤ δ * (t-s) :=
  antitone_comparison drift_antitone hδ cx cy start dxy ht

theorem drift_stability (hδ : 0 ≤ δ)
    (cx : ContinuousOn x (Icc s H)) (cy : ContinuousOn y (Icc s H))
    (start : y s = x s) (dx : ∀ u ∈ Ico s H, HasDerivWithinAt x (drift (x u)) (Ici u) u)
    (dy : ∀ u ∈ Ico s H, ∃ e : ℝ, HasDerivWithinAt y (drift (y u) + e) (Ici u) u ∧ |e| ≤ δ)
    (ht : t ∈ Icc s H) : |y t - x t| ≤ δ * (t-s) := by
  apply drift_comparison hδ cx cy start _ ht
  intro u hu
  obtain ⟨e,de,h⟩ := dy u hu
  exact ⟨0,e,by simpa using dx u hu,de,by simpa using h⟩

theorem branch_law (M u : ℝ) : HasDerivAt (branch M) (drift (branch M u)) u := by
  apply ((square_pos_part _).comp u ((hasDerivAt_id' u).const_sub M)).congr_deriv
  have h : 0 ≤ max 0 (M-u) := le_max_left _ _
  rw [drift,branch,Real.sqrt_sq h,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _))]
  ring

theorem neg_branch_law (M u : ℝ) :
    HasDerivAt (-branch M) (drift ((-branch M) u)) u := by
  apply (branch_law M u).neg.congr_deriv
  simp only [drift,Pi.neg_apply,neg_neg]
  ring

end
end APulso.Feedback
