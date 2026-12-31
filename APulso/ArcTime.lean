import APulso.Arc

/-! The arc equation tests only right derivatives before the last date.
A continuous candidate for the derivative determines both endpoint values. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Set

/-- Recover the derivative relative to the whole closed interval, including
the left derivative at the final date. No equation beyond it is assumed. -/
theorem closed_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s H : ℝ} {u g : ℝ → E}
    (cu : ContinuousOn u (Icc s H)) (cg : ContinuousOn g (Icc s H))
    (d : ∀ t ∈ Ico s H, HasDerivWithinAt u (g t) (Ici t) t) :
    ∀ t ∈ Icc s H, HasDerivWithinAt u (g t) (Icc s H) t := by
  have eqn (x : ℝ) (hx : x ∈ Icc s H) :
      u x = u s + ∫ r in s..x, g r := by
    have sub : Icc s x ⊆ Icc s H := Icc_subset_Icc_right hx.2
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1 (cu.mono sub)
      (fun r hr => (d r ⟨hr.1.le, hr.2.trans_le hx.2⟩).mono Ioi_subset_Ici_self)
      ((cg.mono sub).intervalIntegrable_of_Icc hx.1)]
    abel
  intro t ht
  have : Fact (t ∈ Icc s H) := ⟨ht⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc s H)
    ((cg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (cg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (cg t ht)
  exact (h.const_add (u s)).congr eqn (eqn t ht)

theorem Arc.row_continuous {u : ℝ → State} {f : ℝ → Coeffs} {s H : ℝ}
    (arc : Arc u f s H) (k : Lattice) :
    ContinuousOn (fun t => (u t).val k) (Icc s H) := by
  let get := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
  apply (get.continuous.comp_continuousOn arc.regular).congr
  intro t _
  exact (PeriodicL2.unweight_modes (E := hilbert3 (u t)) (u t).property.1.1 (fun _ => rfl) k).symm

end APulso
