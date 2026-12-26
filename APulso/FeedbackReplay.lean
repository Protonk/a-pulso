import APulso.FrozenFeedback
import APulso.LiveFeedback

/-! Record the controller commands or keep the controller running.
The same unedited paths and interventions admit both comparisons. -/

namespace APulso
open Toromi Toromi.SuccessorProcedure Nine Set Filter
open scoped Topology
noncomputable section

/-- Any common attained continuation preserves both equality and
inequality of full velocities, including when the force is cut. -/
theorem Arc.terminal_eq_iff {u v : ℝ → State} {f : ℝ → Toromi.PeriodicStability.Coeffs} {s H : ℝ}
    (hu : Arc u f s H) (hv : Arc v f s H) (st : s ≤ H) :
    u H = v H ↔ u s = v s :=
  ⟨fun h => hu.backward_unique hv st h (left_mem_Icc.mpr st),
   fun h => hu.unique hv h (right_mem_Icc.mpr st)⟩

namespace Feedback

/-- Two ways of replaying exactly the same intervention on u. -/
structure Comparison (u : ℝ → State) (s H ε : ℝ) (x r : ℝ → State) : Prop where
  original : Live u 0 H
  recorded : Arc x (fun t => liveForce (u t)) s H
  reacting : Live r s H
  jump : x s = addKick (u s) (kick ε)
  same_start : r s = x s

variable {s T H ε : ℝ}

theorem Frozen.compare_live {a : ℝ → ℝ} {x : ℝ → State}
    (hx : Frozen (ux a) s H ε x) (hu : Evolves (ux a) 0 H) (hs : 0 ≤ s) :
    Comparison (ux a) s H ε x (replay a ε s) := by
  refine ⟨?_,?_,live_replay (Arc.restrict hu hs le_rfl) ε,hx.jump,
    (replay_start a ε s).trans hx.jump.symm⟩
  · simp only [Live,liveForce_ux]
    exact hu
  · simp only [liveForce_ux]
    exact hx.path

/-- Both unedited branches meet. The same signed probe separates their
recorded replays, while the reacting replays have identical endpoints
and identical action even before they meet. -/
theorem recorded_vs_live (hs : 0 ≤ s) (st : s < T) (th : T ≤ H) :
    let u := ux (branch T)
    let v := ux (-branch T)
    u s ≠ v s ∧ u H = v H ∧
      ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∃ x y r w,
        Comparison u s H ε x r ∧ Comparison v s H ε y w ∧
        test (x H) ≠ test (y H) ∧ r H = w H ∧
        ∀ t ∈ Icc s H, arcWeight r s t = arcWeight w s t ∧ test (r t) = 0 ∧ test (w t) = 0 := by
  obtain ⟨hu,hv,_,_,meet⟩ := collision T H (hs.trans_lt st) th
  obtain ⟨same,sep⟩ := frozen_collision hs st th
  refine ⟨fun eq => st.not_ge ((meet s).mp eq),same,?_⟩
  filter_upwards [sep] with ε h
  obtain ⟨x,y,hx,hy,diff⟩ := h
  obtain ⟨_,_,_,hr,hw,_⟩ := live_collision hs st th ε
  exact ⟨x,y,_,_,hx.compare_live hu hs,hy.compare_live hv hs,diff,hr.trans hw.symm,
    fun t _ => ⟨replay_weight _ _ _ _,test_replay _ _ _ _,test_replay _ _ _ _⟩⟩

end Feedback
end
end APulso
