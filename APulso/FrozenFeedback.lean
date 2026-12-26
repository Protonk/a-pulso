import APulso.LossFeedback
import APulso.FirstDifference

/-! Replay a transverse kick against a recorded history of controller
commands. A merged pair separates when the commands are held fixed. -/

namespace APulso.Feedback
open Toromi Toromi.SuccessorProcedure Toromi.GlobalControl Nine Set Filter
open scoped Topology
noncomputable section

/-- The command at time t is evaluated on the original path u.
Only the replay v receives the kick at s. -/
structure Frozen (u : ℝ → State) (s H ε : ℝ) (v : ℝ → State) : Prop where
  path : Arc v (fun t => (force (u t)).val) s H
  jump : v s = addKick (u s) (kick ε)

variable {s T H ε : ℝ} {a b : ℝ → ℝ} {v : ℝ → State}

theorem small_frozen (hu : Evolves (ux a) 0 H) (hs : s ∈ Icc 0 H) :
    ∃ x : ℝ → ℝ → State, ∀ᶠ ε in 𝓝[≠] (0:ℝ), Frozen (ux a) s H ε (x ε) := by
  have ex (ε : ℝ) : ∃ v, 3 * |ε| < arcWeight (ux a) s H → Frozen (ux a) s H ε v := by
    by_cases he : 3 * |ε| < arcWeight (ux a) s H
    · obtain ⟨x,hx,h⟩ := Arc.replay (g := force ∘ ux a) hu (force_continuous hu) hs
        (kick ε) (by rwa [kick_size])
      exact ⟨x,fun _ => ⟨h,hx⟩⟩
    exact ⟨ux a,fun h => (he h).elim⟩
  choose x hx using ex
  exact ⟨x,(small_discount a s H).mono hx⟩

theorem Frozen.system (hx : Frozen (ux a) s H ε v) (hu : Evolves (ux a) 0 H)
    (hs : 0 ≤ s) (ne : ε ≠ 0) : RowSystem (change v a ε) a ε s H :=
  change_system (g := fun t => controller (amplitude (ux a t)))
    (Arc.restrict hu hs le_rfl) hx.path hx.jump ne

/-- A first difference on the unedited paths survives in the terminal
test when each replay keeps its original command history. -/
theorem frozen_difference (hu : Evolves (ux a) 0 H) (hv : Evolves (ux b) 0 H)
    (ca : Continuous a) (cb : Continuous b) (hs : 0 ≤ s) (th : T ≤ H)
    (dom : ∀ t ∈ Icc s T, b t ≤ a t) (hit : ∃ t ∈ Ico s T, b t < a t) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∃ x y, Frozen (ux a) s H ε x ∧ Frozen (ux b) s H ε y ∧
      test (x H) ≠ test (y H) := by
  have sh : s ∈ Icc 0 H := by
    obtain ⟨t,ht,_⟩ := hit
    exact ⟨hs,ht.1.trans (ht.2.le.trans th)⟩
  obtain ⟨x,hx⟩ := small_frozen hu sh
  obtain ⟨y,hy⟩ := small_frozen hv sh
  have diff : ∀ᶠ ε in 𝓝[≠] (0:ℝ), test (x ε H) ≠ test (y ε H) := by
    apply first_difference ca cb th dom hit
    · filter_upwards [hx,small_feedback s H] with ε h he using h.system hu hs he.1
    filter_upwards [hy,small_feedback s H] with ε h he using h.system hv hs he.1
  filter_upwards [hx,hy,diff] with ε h₁ h₂ h using ⟨x ε,y ε,h₁,h₂,h⟩

/-- For a kick before the merger, even a clock at or after the merger
distinguishes the two replays of the recorded commands. -/
theorem frozen_collision (hs : 0 ≤ s) (st : s < T) (th : T ≤ H) :
    let u := ux (branch T)
    let v := ux (-branch T)
    u H = v H ∧ ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∃ x y,
      Frozen u s H ε x ∧ Frozen v s H ε y ∧ test (x H) ≠ test (y H) := by
  obtain ⟨hu,hv,_,same,_⟩ := collision T H (hs.trans_lt st) th
  have c : Continuous (branch T) := by unfold branch; fun_prop
  refine ⟨same,frozen_difference hu hv c c.neg hs th ?_ ?_⟩
  · intro t _
    exact neg_le_self (sq_nonneg _)
  exact ⟨s,⟨le_rfl,st⟩,neg_lt_self (pow_pos (lt_max_of_lt_right (sub_pos.mpr st)) 2)⟩

end
end APulso.Feedback
