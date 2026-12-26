import APulso.Nine
import APulso.SideSignal

/-! The small-kick limits hold for any actual family of replays.
The suffix criterion supplies such a family on a neighborhood of zero. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set Filter DrivenRows
open scoped Topology
noncomputable section

structure Transverse (a g : ℝ → ℝ) (s H ε : ℝ) (v : ℝ → State) : Prop where
  path : Arc v (fun t => (ux g t).val) s H
  jump : v s = addKick (ux a s) (kick ε)

variable {a a' g : ℝ → ℝ} {s H : ℝ} {v : ℝ → ℝ → State}

theorem small_discount (a : ℝ → ℝ) (s H : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), 3 * |ε| < arcWeight (ux a) s H := by
  have h : Continuous (fun ε : ℝ => 3 * |ε|) := by fun_prop
  exact (h.continuousWithinAt (x := 0)).tendsto.eventually_lt_const
    (by simpa using arcWeight_pos (ux a) s H)

theorem small_transverse (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (hs : 0 ≤ s) (st : s ≤ H) :
    ∃ v : ℝ → ℝ → State, ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse a (a'+a) s H ε (v ε) := by
  have ex (ε : ℝ) : ∃ u, 3 * |ε| < arcWeight (ux a) s H → Transverse a (a'+a) s H ε u := by
    by_cases h : 3 * |ε| < arcWeight (ux a) s H
    · obtain ⟨u,jump,hu⟩ := (x_arc a a' da 0 H).replay (x_force a a' da ca').continuousOn
        ⟨hs,st⟩ (kick ε) (by rwa [kick_size])
      exact ⟨u,fun _ => ⟨hu,jump⟩⟩
    exact ⟨ux a,fun h' => (h h').elim⟩
  choose u hu using ex
  exact ⟨u,(small_discount a s H).mono hu⟩

theorem small_feedback (s H : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), ε ≠ 0 ∧ |ε| * (H-s) < 1 := by
  have h : Continuous (fun ε : ℝ => |ε| * (H-s)) := by fun_prop
  exact Eventually.and self_mem_nhdsWithin
    ((h.continuousWithinAt (x := 0)).tendsto.eventually_lt_const (by simp))

theorem feedbackCost_tendsto (a : ℝ → ℝ) (s H : ℝ) :
    Tendsto (fun ε => feedbackCost a ε s H) (𝓝[≠] 0) (𝓝 0) := by
  have c : ContinuousAt (fun ε => feedbackCost a ε s H) 0 := by
    unfold feedbackCost
    fun_prop (disch := simp)
  simpa [feedbackCost] using c.continuousWithinAt (s := {(0:ℝ)}ᶜ) |>.tendsto

private theorem limit_of_error {f : ℝ → ℝ} {C L : ℝ}
    (bound : ∀ᶠ ε in 𝓝[≠] (0:ℝ), |f ε - L| ≤ C * feedbackCost a ε s H) :
    Tendsto f (𝓝[≠] 0) (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) bound
    (by simpa using (feedbackCost_tendsto a s H).const_mul C)

theorem test_limit (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse a g s H ε (v ε)) (st : s ≤ H) (ca : Continuous a) :
    Tendsto (fun ε => test (v ε H) / ε) (𝓝[≠] 0) (𝓝 (response 2 s H (input a s))) := by
  apply limit_of_error (C := 1) (a := a) (s := s) (H := H)
  filter_upwards [hv,small_feedback s H] with ε h he
  rw [one_mul]
  exact test_accuracy base h.path h.jump he.1 st he.2 ca

/-- The signed excess at the original vertical frequency remembers the
unweighted time integral of the direct response. -/
theorem return_limit (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse a g s H ε (v ε)) (st : s ≤ H) (ca : Continuous a) :
    Tendsto (fun ε => -(row (v ε H) 0 - row (ux a H) 0).re / ε^2) (𝓝[≠] 0)
      (𝓝 (Real.exp (-(H-s)) * ∫ t in s..H, response 2 s t (input a s))) := by
  apply limit_of_error (C := Real.exp (-(H-s)) * (H-s)) (a := a) (s := s) (H := H)
  filter_upwards [hv,small_feedback s H] with ε h he
  exact return_accuracy base h.path h.jump he.1 st he.2 ca

/-- The second sideband remembers an exponentially weighted integral. -/
theorem side_limit (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse a g s H ε (v ε)) (st : s ≤ H) (ca : Continuous a) :
    Tendsto (fun ε => -2 * (row (v ε H) 2 - row (ux a H) 2).re / ε^2) (𝓝[≠] 0)
      (𝓝 (Real.exp (-(H-s)) * ∫ t in s..H, Real.exp (4*(t-H)) * response 2 s t (input a s))) := by
  apply limit_of_error (C := 2 * (H-s)) (a := a) (s := s) (H := H)
  filter_upwards [hv,small_feedback s H] with ε h he
  exact side_accuracy base h.path h.jump he.1 st he.2 ca

end
end APulso.Nine
