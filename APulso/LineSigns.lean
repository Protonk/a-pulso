import APulso.LineLoss
import APulso.LineDrop
import APulso.TailExchange

/-! A positive squared-distance gap forces both signs of nonlinear
work beyond every fixed multiple of the slope square, at the same
attained dates. Only finite tests enter the loss comparison. -/

namespace APulso.LineWork
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Finset Filter
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T : ℝ}

theorem balance (v : State) : HasSum (work v) 0 := by
  obtain ⟨summable,total⟩ := Brocot.rowWork_sum_zero v
  have h := summable.hasSum.mul_left (2:ℝ)
  rw [total,mul_zero] at h
  exact h

/-- One finite negative sum gives a disjoint finite positive sum
above the same threshold. -/
theorem opposite (v : State) {F : Finset Lattice} {B : ℝ}
    (large : B < -(∑ p ∈ F, work v p)) :
    ∃ G : Finset Lattice, Disjoint G F ∧ B < ∑ p ∈ G, work v p := by
  have le : B + (∑ p ∈ F, work v p) < 0 := by linarith
  obtain ⟨I,hi,sub⟩ := (((balance v).eventually (lt_mem_nhds le)).and
    (eventually_ge_atTop F)).exists
  refine ⟨I \ F,sdiff_disjoint,?_⟩
  rw [sum_sdiff_eq_sub sub]
  exact lt_sub_iff_add_lt.mpr hi

/-- Every sufficiently late uniform upper bound on outward work
would give a common integrable bound on the loss of every finite sum. -/
theorem outward (h : Run u g s T) (gap : 0 < TerminalMass.gap u g s T) (K : ℝ) :
    ∃ᶠ t in 𝓝[<] T, ∃ F : Finset Lattice,
      K * Brocot.slopeSize (u t) < -(∑ p ∈ F, work (u t) p) := by
  by_contra no
  rw [not_frequently] at no
  obtain ⟨b,hb,good⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp no
  apply gap.ne'
  apply no_gap h K
  filter_upwards [Ico_mem_nhdsLT h.lt,Ico_mem_nhdsLT hb] with r hr br t ht F
  refine loss h hr ⟨hr.1.trans ht.1,ht.2⟩ ht.1 F (fun q hq => ?_)
  exact le_of_not_gt fun big => good (show q ∈ Set.Ico b T from
    ⟨br.1.trans hq.1,hq.2.trans_lt ht.2⟩) ⟨F,big⟩

end
end APulso.LineWork
