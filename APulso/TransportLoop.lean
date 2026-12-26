import APulso.TrialReplay
import APulso.CoastReplay

/-! The map from a proposed transport term to the term actually
produced under its commands is a contraction for a small kick.
At a fixed point these commands are exactly those of the controller
applied to the evolving field. -/

namespace APulso.Feedback
open Toromi Toromi.SuccessorProcedure Nine Set
noncomputable section

def transport (u : ℝ → State) (ε s t : ℝ) := -2 * speed ε s t * test (u t)

variable {c s H ε d B : ℝ} {r a b q x y : ℝ → ℝ} {u v : ℝ → State}

namespace ReplayStep

theorem transport_cap (h : ReplayStep c s H ε r a b u)
    (hr : Reserve c s H ε d B) (ne : ε ≠ 0) (cap : ∀ t ∈ Icc s H, |r t| ≤ d)
    (t : ℝ) (ht : t ∈ Icc s H) : |transport u ε s t| ≤ d := by
  have ctrl := fun x hx => (h.bound hr.radius cap x hx).trans hr.size
  have bound := fun i t ht => row_bound (h.rows ne) hr.short.le ctrl i (t := t) ht
  rw [transport,← test_feed ne u b,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (feed_bound _ bound _ _ ht)) (by positivity)).trans
  apply le_trans _ hr.fits
  have b0 := (abs_nonneg _).trans (ctrl t ht)
  have sh := sub_nonneg.mpr (ht.1.trans ht.2)
  linarith only [show 0 ≤ |ε|^2 * (H-s) * B from by positivity]

/-- The two transfers each cost a factor of the kick amplitude. -/
theorem transport_lipschitz (h : ReplayStep c s H ε r a b u)
    (k : ReplayStep c s H ε q x y v)
    (ne : ε ≠ 0) (small : |ε| * (H-s) ≤ 1/2)
    {D : ℝ} (hd : 0 ≤ D) (gap : ∀ t ∈ Icc s H, |r t - q t| ≤ D)
    (t : ℝ) (ht : t ∈ Icc s H) :
    |transport u ε s t - transport v ε s t| ≤ (2 * (|ε| * (H-s)))^2 * D := by
  have tests := test_lipschitz (h.rows ne) (k.rows ne) ne small
    (h.compare k.toTrial hd gap) ht
  have speed_le : |speed ε s t| ≤ |ε| := by
    rw [speed,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (sub_nonneg.mpr ht.1)))
  rw [transport,transport,← mul_sub,abs_mul,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left speed_le (by norm_num)) tests
    (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

/-- The measured amplitude obeys the planned scalar equation at
a fixed point. The residual between plan and field then solves
the homogeneous heat equation with zero initial value. -/
theorem close (h : ReplayStep c s H ε r a b u) (ne : ε ≠ 0)
    (fixed : EqOn r (transport u ε s) (Icc s H)) : Evolves u s H := by
  have start : amplitude (u s) = a s := by
    rw [amplitude_change ne u b,(h.rows ne).init,h.start,h.init]
    simp
  have ca : ContinuousOn (fun t => amplitude (u t)) (Icc s H) :=
    (Complex.continuous_re.comp_continuousOn (row_cont h.path 0)).const_mul 2
  have matchPlan : EqOn (fun t => amplitude (u t)) a (Icc s H) := by
    intro t ht
    have cmp := antitone_comparison (b := fun y => -y) (fun _ _ p => neg_le_neg p)
      (le_refl (0:ℝ)) h.ca.continuousOn ca start (by
        intro x hx
        have m : x ∈ Icc s H := ⟨hx.1,hx.2.le⟩
        have row := amplitude_law h.path (continuous_controller.comp h.ca).continuousOn
          h.jump ne x hx
        refine ⟨controller (a x) + r x,controller (a x) + r x,?_,?_,by simp⟩
        · apply (h.target x m).hasDerivWithinAt.congr_deriv
          rw [controller]; ring
        apply row.congr_deriv
        rw [fixed m,transport,Function.comp_apply]; ring) ht
    simpa [sub_eq_zero] using cmp
  apply h.path.changeForce
  intro t ht
  have eq : amplitude (u t) = a t := matchPlan ⟨ht.1,ht.2.le⟩
  simp only [force,ux,Function.comp_apply,eq]

end ReplayStep

private def clip (d x : ℝ) := max (min x d) (-d)

private theorem clip_bound (hd : 0 ≤ d) (x : ℝ) : |clip d x| ≤ d :=
  abs_le.mpr ⟨le_max_right _ _,max_le (min_le_right _ _) (neg_le_self hd)⟩

private theorem clip_gap (d x y : ℝ) : |clip d x - clip d y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  simpa using abs_min_sub_min_le_max x d y d

/-- Close the scalar loop without assuming existence for the coupled
system. Clip trial inputs to the chosen radius. The output already
respects the radius, so clipping is inactive at the fixed point. -/
theorem Reserve.evolve (hr : Reserve c s H ε d B) (hs : 0 ≤ s) (st : s ≤ H) (ne : ε ≠ 0) :
    ∃ u : ℝ → State, Evolves u s H ∧ u s = addKick (Wave.cosine xMode c) (kick ε) ∧
      ∀ t ∈ Icc s H, 0 < Toromi.Lifetime.observable (u t) := by
  let P (r f : ℝ → ℝ) := ∃ a b u, ReplayStep c s H ε (clip d ∘ r) a b u ∧
    f = transport u ε s
  have step (r : ℝ → ℝ) (cr : Continuous r) :
      ∃ f, ContinuousOn f (Icc s H) ∧ P r f := by
    have ck : Continuous (clip d ∘ r) := by unfold clip; fun_prop
    obtain ⟨a,b,u,h⟩ := hr.replay hs st ck (fun _ _ => clip_bound hr.radius _)
    refine ⟨_,?_,a,b,u,h,rfl⟩
    exact ContinuousOn.mul (by unfold speed; fun_prop) (test_cont h.path)
  have short : (2 * (|ε| * (H-s)))^2 < 1 := by
    have span := sub_nonneg.mpr st
    exact (sq_lt_one_iff_abs_lt_one _).mpr (by rw [abs_of_nonneg (by positivity)]
                                               linarith [hr.short])
  obtain ⟨r,_,_,⟨a,b,u,h,rfl⟩,fixed⟩ := path_fixed st (sq_nonneg _) short P step (by
    rintro r q _ _ ⟨a,b,u,h,rfl⟩ ⟨x,y,v,k,rfl⟩ D hd gap
    exact h.transport_lipschitz k ne hr.short.le hd (fun t ht =>
      (clip_gap d (r t) (q t)).trans (gap t ht)))
  have bound : ∀ t ∈ Icc s H, |(clip d ∘ r) t| ≤ d := fun _ _ => clip_bound hr.radius _
  refine ⟨u,h.close ne ?_,?_,h.fresh hr bound⟩
  · intro t ht
    have le := abs_le.mp (h.transport_cap hr ne bound t ht)
    rw [Function.comp_apply,fixed ht,clip,min_eq_left le.2,max_eq_left le.1]
  simpa only [ux,h.start] using h.jump

end
end APulso.Feedback
