import APulso.PhysicalRows
import APulso.RecoverEquation
import APulso.RowsH3
import APulso.ForcedValue

/-! The finite-interval equivalence of §1.28.3, in the normalized
periodic coordinates. Both input hypotheses are on physical functions.
The state representation enforces mean zero and incompressibility. -/

namespace APulso
open Toromi Toromi.SuccessorProcedure Toromi.TorusSeries Set
open scoped ContDiff

variable {s H : ℝ} {u g : ℝ → State} {a : State}

theorem Arc.periodic_pair_of_smooth (arc : Arc u (fun t => (g t).val) s H)
    (st : s < H) (initial : Lifetime.SpatiallySmooth (u s))
    (force : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => velocity (g z.1).val j z.2)
      (Icc s H ×ˢ univ)) :
    PeriodicPair u (fun t => (g t).val) s H :=
  arc.periodic_pair st (rapid_initial initial) (physical_rows st force)

/-- Recover the coefficient equation and strong continuity from the
physical solution. No extra regularity of the path into H³ is assumed. -/
theorem PeriodicPair.arc {f : ℝ → PeriodicStability.Coeffs} (pair : PeriodicPair u f s H)
    (st : s < H) (force : Rows (Icc s H) 0 f) : Arc u f s H := by
  have h := physical_rows st pair.velocity_smooth
  refine ⟨(h 0).hilbert3_continuous, fun t ht k => ?_⟩
  exact (pair.rows_derivative st (h 1) force t
    (Ico_subset_Icc_self ht) k).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Arrival is equivalent to existence of a smooth periodic pair in
the state representation with its prescribed zero-mean pressure. -/
theorem smooth_arrival_iff (st : s < H) (initial : Lifetime.SpatiallySmooth a)
    (force : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => velocity (g z.1).val j z.2)
      (Icc s H ×ˢ univ)) :
    (forcedEndpoint g s H a).isSome ↔
      ∃ u : ℝ → State, u s = a ∧ PeriodicPair u (fun t => (g t).val) s H := by
  rw [forcedEndpoint_isSome_iff st.le, forcedValue_pos_iff st.le]
  constructor
  · rintro ⟨u,rfl,arc⟩
    exact ⟨u,rfl,arc.periodic_pair_of_smooth st initial force⟩
  · rintro ⟨u,h,pair⟩
    exact ⟨u,h,pair.arc st (physical_rows st force 0)⟩

end APulso
