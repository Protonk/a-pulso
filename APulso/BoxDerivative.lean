import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Pass from pointwise time derivatives to a derivative in the uniform norm.
A compact spatial box suffices. No extension in time is needed. -/

namespace APulso
open Set

variable {K : Type*} [TopologicalSpace K] {s H : ℝ} {f g : ℝ → C(K, ℂ)}

theorem box_continuous
    (cf : ContinuousOn (fun z : ℝ × K => f z.1 z.2) (Icc s H ×ˢ univ)) :
    ContinuousOn f (Icc s H) :=
  ContinuousMap.continuousOn_of_continuousOn_uncurry f cf

/-- Integrate each point evaluation first. The same integral then recovers
the whole continuous spatial field and differentiates through either end. -/
theorem box_derivative [CompactSpace K]
    (cf : ContinuousOn (fun z : ℝ × K => f z.1 z.2) (Icc s H ×ˢ univ))
    (cg : ContinuousOn (fun z : ℝ × K => g z.1 z.2) (Icc s H ×ˢ univ))
    (d : ∀ t ∈ Icc s H, ∀ k, HasDerivWithinAt (fun r => f r k) (g t k) (Icc s H) t)
    (t : ℝ) (ht : t ∈ Icc s H) : HasDerivWithinAt f (g t) (Icc s H) t := by
  have c := box_continuous cg
  have eqn (x : ℝ) (hx : x ∈ Icc s H) :
      f x = f s + ∫ r in s..x, g r := by
    have sub : Icc s x ⊆ Icc s H := Icc_subset_Icc_right hx.2
    ext k
    let ev : C(K, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ k
    change ev (f x) = ev (f s) + ev (∫ r in s..x, g r)
    rw [← ev.intervalIntegral_comp_comm ((c.mono sub).intervalIntegrable_of_Icc hx.1)]
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (ev.continuous.comp_continuousOn ((box_continuous cf).mono sub))
      (fun r hr => (d r (sub (Ioo_subset_Icc_self hr)) k).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le hx.2)))
      ((ev.continuous.comp_continuousOn (c.mono sub)).intervalIntegrable_of_Icc hx.1)).symm
  have : Fact (t ∈ Icc s H) := ⟨ht⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc s H)
    ((c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (c t ht)
  exact (h.const_add (f s)).congr eqn (eqn t ht)

end APulso
