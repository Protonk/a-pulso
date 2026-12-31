import APulso.SmoothArrival
import APulso.VerticalScale

/-! The switch-off reading for a smooth state. Every finite horizon
uses the same unforced velocity and its zero-mean periodic pressure. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.PeriodicStability Toromi.SuccessorProcedure

private theorem zero_force_rows (I : Set ℝ) : ∀ n, Rows I n (fun _ => (0 : Coeffs)) := by
  have zero : Rapid I (fun _ => (0 : Coeffs)) := fun _ => ⟨0, by simp⟩
  intro n
  induction n with
  | zero => exact ⟨zero, fun _ => continuousOn_const⟩
  | succ n ih => exact ⟨zero, _, ih, fun t _ _ => hasDerivWithinAt_const t I 0⟩

/-- For a spatially smooth initial state, positivity of the reading
is equivalent to a smooth periodic coast through every positive date,
including smoothness at release. -/
theorem observable_positive_iff_smooth_coast {a : State} (initial : Lifetime.SpatiallySmooth a) :
    0 < observable a ↔ ∀ H : ℝ, 0 < H →
      PeriodicPair (PeriodicIVP.flow.value a) (fun _ => 0) 0 H := by
  constructor
  · intro positive H hH
    have arc := Arc.of_coast ((exactWeight a).global_of_pos positive H hH.le)
    refine arc.periodic_pair hH ?_ (zero_force_rows _)
    rw [PeriodicIVP.flow.initial]
    exact rapid_initial initial
  intro coast
  apply observable_pos_of_arcs
  intro T hT
  -- Restricting a longer prefix covers T = 0 as well.
  have pos : 0 < T+1 := by positivity
  have arc := (coast (T+1) pos).arc pos (zero_force_rows _ 0)
  exact ⟨_, PeriodicIVP.flow.initial a, arc.restrict le_rfl (lt_add_one T).le⟩

end APulso
