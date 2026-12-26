import APulso.CarryScalar
import APulso.CarryRows

/-! Strict comparison at an attained observation time. A nonnegative
advective correction need only be strictly positive at the clock being
tested. The comparison includes the extinction time of the unedited
branch and all later clocks at which the sign persists. -/

namespace APulso.Feedback
open Toromi.SuccessorProcedure Toromi.GlobalControl Set Nine
open scoped Topology
noncomputable section

variable {s t H M ε : ℝ}

/-- A continuous right-hand side precludes first contact from below at
a clock where that right-hand side is strictly negative. The endpoint
itself need not carry a derivative. -/
private theorem no_contact {w d : ℝ → ℝ} (st : s < t)
    (cw : ContinuousOn w (Icc s t)) (cd : ContinuousOn d (Icc s t))
    (law : ∀ x ∈ Ico s t, HasDerivWithinAt w (d x) (Ici x) x)
    (start : w s ≤ 0) (down : ∀ x ∈ Ioo s t, 0 < w x → d x ≤ 0)
    (strict : w t = 0 → d t < 0) : w t < 0 := by
  have upper (r : ℝ) (hr : r ∈ Icc s t) : w r ≤ 0 := by
    have cp : Continuous (fun x : ℝ => (max 0 x)^2) :=
      continuous_iff_continuousAt.mpr (fun x => (square_pos_part x).continuousAt)
    have dec := integrate_upper (f := fun x => (max 0 (w x))^2) (g := fun _ => 0)
      hr.1 (cp.comp_continuousOn (cw.mono (Icc_subset_Icc_right hr.2))) continuousOn_const (by
        intro x hx
        have xt := hx.2.trans_le hr.2
        refine ⟨_, (square_pos_part (w x)).comp_hasDerivWithinAt x (law x ⟨hx.1,xt⟩), ?_⟩
        rcases le_or_gt (w x) 0 with h|h
        · simp [max_eq_left h]
        have sx := hx.1.lt_of_ne (by rintro rfl; exact (not_lt_of_ge start) h)
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) (le_max_left _ _)) (down x ⟨sx,xt⟩ h))
    have nonpos : (max 0 (w r))^2 ≤ 0 := by simpa [max_eq_left start] using dec
    exact (le_max_right _ _).trans (sq_eq_zero_iff.mp (le_antisymm nonpos (sq_nonneg _))).le
  refine (upper t ⟨st.le,le_rfl⟩).lt_of_ne fun eq => ?_
  obtain ⟨c,hc,neg⟩ := exists_between (strict eq)
  have small : {x | d x < c} ∈ 𝓝[≤] t := by
    rw [← nhdsWithin_Icc_eq_nhdsLE st]
    exact Filter.Tendsto.eventually_lt_const hc (cd t ⟨st.le,le_rfl⟩)
  obtain ⟨r,rt,bound⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp small
  have mt := max_lt st rt
  have dec := integrate_upper (g := fun _ => c) mt.le
    (cw.mono (Icc_subset_Icc_left (le_max_left _ _))) continuousOn_const (by
      intro x hx
      exact ⟨_, law x ⟨(le_max_left _ _).trans hx.1,hx.2⟩,
        (show d x < c from bound ⟨(le_max_right _ _).trans hx.1,hx.2.le⟩).le⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul, eq] at dec
  exact (not_lt_of_ge dec) (add_neg_of_nonpos_of_neg
    (upper _ ⟨le_max_left _ _,mt.le⟩) (mul_neg_of_pos_of_neg (sub_pos.mpr mt) neg))

/-- A strict input gap at the observation time suffices when the two
inputs were weakly ordered earlier. No lower bound on the duration or
size of the strict gap is needed. -/
theorem antitone_strict_comparison {b x y f g : ℝ → ℝ} (st : s < t)
    (cb : Continuous b) (ant : Antitone b)
    (cx : ContinuousOn x (Icc s t)) (cy : ContinuousOn y (Icc s t))
    (cf : ContinuousOn f (Icc s t)) (cg : ContinuousOn g (Icc s t))
    (start : x s ≤ y s)
    (dx : ∀ u ∈ Ico s t, HasDerivWithinAt x (b (x u) + f u) (Ici u) u)
    (dy : ∀ u ∈ Ico s t, HasDerivWithinAt y (b (y u) + g u) (Ici u) u)
    (weak : ∀ u ∈ Ioo s t, f u ≤ g u) (strict : f t < g t) : x t < y t := by
  apply sub_neg.mp
  refine no_contact (w := x - y) st (cx.sub cy)
    (((cb.comp_continuousOn cx).add cf).sub ((cb.comp_continuousOn cy).add cg))
    (fun u hu => (dx u hu).sub (dy u hu)) (sub_nonpos.mpr start) ?_ ?_
  · intro u hu pos
    exact sub_nonpos.mpr (add_le_add (ant (sub_pos.mp pos).le) (weak u hu))
  · intro eq
    exact sub_neg.mpr (add_lt_add_of_le_of_lt (congrArg b (sub_eq_zero.mp eq)).le strict)

variable {u : ℝ → State}

private theorem jump_amplitude (a : ℝ → ℝ) (s ε : ℝ) :
    amplitude (addKick (ux a s) (kick ε)) = a s := by
  simpa only [amplitude, row, addKick, Pi.add_apply, PiLp.add_apply, kick_flat, add_zero]
    using amplitude_ux a s

private theorem speed_test (ne : ε ≠ 0) (s x z : ℝ) :
    2 * speed ε s x * z = 2 * ε^2 * Real.exp (-(x-s)) * (z / ε) := by
  unfold speed
  field_simp

private theorem Evolves.advective_input (hu : Evolves u s H) (ht : t ≤ H) :
    ContinuousOn (fun x => -(2 * speed ε s x * test (u x))) (Icc s t) := by
  exact ((ContinuousOn.mul (f := fun x => 2 * speed ε s x) (by unfold speed; fun_prop)
    (test_cont hu)).neg).mono (Icc_subset_Icc_right ht)

/-- A positive normalized test pushes the positive branch strictly
downward, even at and after its unperturbed extinction time. -/
theorem Evolves.below_branch (hu : Evolves u s H)
    (jump : u s = addKick (ux (branch M) s) (kick ε)) (ne : ε ≠ 0)
    (sig : ∀ x ∈ Ioc s H, 0 < test (u x) / ε) :
    ∀ t ∈ Ioc s H, amplitude (u t) < branch M t := by
  intro t ht
  have pos (x : ℝ) (hx : x ∈ Ioc s H) : 0 < 2 * speed ε s x * test (u x) := by
    rw [speed_test ne]
    exact mul_pos (by positivity) (sig x hx)
  have ca : ContinuousOn (fun x => amplitude (u x)) (Icc s H) :=
    (Complex.continuous_re.comp_continuousOn (row_cont hu 0)).const_mul 2
  refine antitone_strict_comparison (x := fun x => amplitude (u x)) (y := branch M)
    (g := fun _ => 0) ht.1 (by unfold drift; fun_prop) drift_antitone
    (ca.mono (Icc_subset_Icc_right ht.2)) (by unfold branch; fun_prop)
    (hu.advective_input (ε := ε) ht.2) continuousOn_const
    (by rw [jump, jump_amplitude]) ?_ ?_ ?_ (neg_lt_zero.mpr (pos t ht))
  · intro x hx
    simpa only [sub_eq_add_neg] using hu.amplitude_law jump ne x ⟨hx.1,hx.2.trans_le ht.2⟩
  · intro x _
    rw [add_zero]
    exact (branch_law M x).hasDerivWithinAt
  · exact fun x hx => neg_nonpos.mpr (pos x ⟨hx.1,hx.2.le.trans ht.2⟩).le

/-- The opposite signed test pushes the negative branch strictly upward. -/
theorem Evolves.above_neg_branch (hu : Evolves u s H)
    (jump : u s = addKick (ux (-branch M) s) (kick ε)) (ne : ε ≠ 0)
    (sig : ∀ x ∈ Ioc s H, test (u x) / ε < 0) :
    ∀ t ∈ Ioc s H, (-branch M) t < amplitude (u t) := by
  intro t ht
  have neg (x : ℝ) (hx : x ∈ Ioc s H) : 2 * speed ε s x * test (u x) < 0 := by
    rw [speed_test ne]
    exact mul_neg_of_pos_of_neg (by positivity) (sig x hx)
  have ca : ContinuousOn (fun x => amplitude (u x)) (Icc s H) :=
    (Complex.continuous_re.comp_continuousOn (row_cont hu 0)).const_mul 2
  refine antitone_strict_comparison (x := -branch M) (y := fun x => amplitude (u x))
    (f := fun _ => 0) ht.1 (by unfold drift; fun_prop) drift_antitone
    (by unfold branch; fun_prop) (ca.mono (Icc_subset_Icc_right ht.2))
    continuousOn_const (hu.advective_input (ε := ε) ht.2)
    (by rw [jump, jump_amplitude]) ?_ ?_ ?_ (neg_pos.mpr (neg t ht))
  · intro x _
    rw [add_zero]
    exact (neg_branch_law M x).hasDerivWithinAt
  · intro x hx
    simpa only [sub_eq_add_neg] using hu.amplitude_law jump ne x ⟨hx.1,hx.2.trans_le ht.2⟩
  · exact fun x hx => neg_nonneg.mpr (neg x ⟨hx.1,hx.2.le.trans ht.2⟩).le

end
end APulso.Feedback
