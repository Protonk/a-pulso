import APulso.FrameDirection
import APulso.FrameWindow
import APulso.UniformTail

/-! Choose a time cut by the force alone. Once the accuracy is fixed,
one threshold works for every initial condition and every clock. -/

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.TorusSeries Toromi.GlobalControl
open Toromi.Lifetime Toromi.SuccessorProcedure Set Filter MeasureTheory
noncomputable section

variable (e : Point) (hne : ∀ k : Lattice, k ≠ 0 → rate e k ≠ 0)
  {g : ℝ → State} (cg : ContinuousOn (fun x => hilbert5 (g x)) (Ici 0))
  (fin : IntegrableOn (fun r => minusOne (g r).val) (Ici 0))

include hne cg fin

theorem uniform_value (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ a : State, ∀ t : ℝ, 0 ≤ t →
      |forcedValue (moving e L g) 0 t observable a - observable a| < ε := by
  obtain ⟨H,hH,late⟩ := small_tail fin (show 0 < ε/3 by positivity)
  filter_upwards [window e hne hH (cg.mono Icc_subset_Ici_self)
    (ε/3) (by positivity)] with L early
  intro a t ht
  have tail : ∀ s, H ≤ s → 3 * (∫ x in H..s, minusOne (moving e L g x).val) ≤ ε/3 := by
    simpa only [moving_size] using late
  exact (extend_window hH early tail a t ht
    (moving_continuous e L (cg.mono Icc_subset_Ici_self))).trans_lt (by linarith)

/-- One acceleration serves the whole positive superlevel set.
The initial state determines the path, the horizon does not. -/
theorem global_above (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ a : State, η ≤ observable a →
      ∃ u : ℝ → State, u 0 = a ∧ GlobalArc u (fun t => (moving e L g t).val) ∧
        ∀ t : ℝ, 0 ≤ t → observable a - η/2 ≤ arcWeight u 0 t * observable (u t) := by
  filter_upwards [uniform_value e hne cg fin (η/2) (half_pos hη)] with L ok
  intro a ha
  exact globalArc_of_gap ((half_lt_self hη).trans_le ha) fun t ht => (ok a t ht).le

end
end APulso.Frame
