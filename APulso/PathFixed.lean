import APulso.ReturnSignal
import Mathlib.Topology.MetricSpace.Contracting

/-! A contraction on scalar command histories. The input is extended
continuously beyond the interval. Only its restriction is compared.
A relation lets a step return additional witnesses such as a fluid arc. -/

namespace APulso
open Set
noncomputable section

theorem path_fixed {s H K : ℝ} (st : s ≤ H) (k0 : 0 ≤ K) (k1 : K < 1)
    (P : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (step : ∀ x, Continuous x → ∃ u, ContinuousOn u (Icc s H) ∧ P x u)
    (lip : ∀ x y u v, P x u → P y v → ∀ d : ℝ, 0 ≤ d →
      (∀ t ∈ Icc s H, |x t - y t| ≤ d) → ∀ t ∈ Icc s H, |u t - v t| ≤ K * d) :
    ∃ x u, Continuous x ∧ P x u ∧ EqOn x u (Icc s H) := by
  let E (x : C(↥(Icc s H), ℝ)) := IccExtend st x
  have ce (x : C(↥(Icc s H), ℝ)) : Continuous (E x) := x.continuous.Icc_extend'
  choose u cu pu using fun x => step (E x) (ce x)
  let F : C(↥(Icc s H), ℝ) → C(↥(Icc s H), ℝ) :=
    fun x => ⟨_,continuousOn_iff_continuous_domRestrict.mp (cu x)⟩
  have hf : ContractingWith ⟨K,k0⟩ F := by
    refine ⟨k1,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    apply (ContinuousMap.dist_le (mul_nonneg k0 dist_nonneg)).mpr
    intro t
    rw [Real.dist_eq]
    refine lip _ _ _ _ (pu x) (pu y) _ dist_nonneg ?_ t.1 t.2
    intro z hz
    rw [show E x z = x ⟨z,hz⟩ from IccExtend_of_mem st x hz,
      show E y z = y ⟨z,hz⟩ from IccExtend_of_mem st y hz, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  let x := hf.fixedPoint F
  have fixed : F x = x := hf.fixedPoint_isFixedPt
  refine ⟨E x,u x,ce x,pu x,?_⟩
  intro t ht
  exact (IccExtend_of_mem st x ht).trans (congrArg (fun y => y ⟨t,ht⟩) fixed.symm)

end
end APulso
