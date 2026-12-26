import APulso.EditedFailure
import APulso.Tests

/-! The total discounted response is a limit of integrated kicks.
The time and inserted velocity are fixed. Every finite continuation
after the horizon can be tested using the same accuracy threshold. -/

namespace APulso.Mesh
open Toromi Toromi.SuccessorProcedure Set Filter
open scoped Topology
noncomputable section
variable {ι : Type*} {l : Filter ι} {size : ι → ℝ} {g : ℝ → State} {H τ ε : ℝ}

/-- Uniform in the tail, including nonattainment on either forced
piece. A value of zero alone does not identify the cause. -/
theorem edited_uniform (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (ht : τ ∈ Icc 0 H) (a d : State) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ tail, |payoff ((p i).edited (Primitive.path g hH) d τ ++ tail) a -
      editedValue g τ H d (payoff tail) a| < ε := by
  by_cases pre : ∃ v : ℝ → State, v 0 = a ∧ Arc v (fun x => (g x).val) 0 τ
  · obtain ⟨v,init,hv⟩ := pre
    subst a
    by_cases post : ∃ u : ℝ → State, u τ = addKick (v τ) d ∧ Arc u (fun x => (g x).val) τ H
    · obtain ⟨u,jump,hu⟩ := post
      filter_upwards [edited_eventually_close p fine hH cg ht hv hu jump he] with i ok
      intro tail
      rw [editedValue, hv.value ht.1 rfl, hu.value ht.2 jump, ← mul_assoc]
      exact ok tail
    filter_upwards [edited_post_failure p fine hH cg ht hv d post he] with i ok
    intro tail
    rw [editedValue, hv.value ht.1 rfl, forcedValue_of_failure _ post, mul_zero, sub_zero,
      abs_of_nonneg (payoff_nonneg _ _)]
    exact ok tail
  filter_upwards [edited_pre_failure p fine hH cg ht a d pre he] with i ok
  intro tail
  rw [editedValue, forcedValue_of_failure _ pre, sub_zero, abs_of_nonneg (payoff_nonneg _ _)]
  exact ok tail

theorem edited_payoff_tendsto (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (ht : τ ∈ Icc 0 H) (a d : State) (tail : List Instruction) :
    Tendsto (fun i => payoff ((p i).edited (Primitive.path g hH) d τ ++ tail) a) l
      (𝓝 (editedValue g τ H d (payoff tail) a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [edited_uniform p fine hH cg ht a d he] with i ok
  rw [Real.dist_eq]
  exact ok tail

end
end APulso.Mesh
