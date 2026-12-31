import APulso.CutMatched

/-! A missing endpoint forces the scaled matched rate to reach a fixed
positive threshold arbitrarily late, for every attained starting date. -/

namespace APulso.CutFlow
open Toromi.SuccessorProcedure TerminalRows TerminalJoin Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

/-- The right derivative of the root drop contributes a factor of one half. -/
def matchedThreshold : ℝ := peakThreshold / 2

theorem matchedThreshold_pos : 0 < matchedThreshold := half_pos peakThreshold_pos

theorem matchedThreshold_eq : matchedThreshold = 1 / 262144000 := by
  norm_num [matchedThreshold, peakThreshold, workThreshold]

theorem missed_matched_bound (h : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ᶠ t in 𝓝[<] T, matchedThreshold ≤ Real.sqrt (T-t) * matchedRate u g r t := by
  refine (missed_joint_bound h miss r hr 0).mono ?_
  rintro t ⟨_,lt,F,all⟩
  have bound := (all ∅ (by simp)).2
  have le : peakThreshold / (2 * Real.sqrt (T-t)) ≤ matchedRate u g r t :=
    bound.trans ((matched_summable u g r t).sum_le_tsum (F \ ∅) (fun _ _ => matched_nn ..))
  have rp := Real.sqrt_pos.mpr (sub_pos.mpr lt)
  unfold matchedThreshold
  linarith only [(div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (T-t))).mp le]

/-- It suffices to stay strictly below the threshold on a final interval. -/
theorem matched_threshold_criterion (h : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔
      ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * matchedRate u g r t < matchedThreshold := by
  refine ⟨fun join => (matched_limit h join r).eventually (gt_mem_nhds matchedThreshold_pos),
    fun small => ?_⟩
  by_contra miss
  obtain ⟨_,big,low⟩ := ((missed_matched_bound h hr miss).and_eventually small).exists
  exact big.not_gt low

/-- Extended reals include the case of an unbounded scaled rate. -/
theorem matched_limsup_criterion (h : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔
      limsup (fun t => ((Real.sqrt (T-t) * matchedRate u g r t : ℝ) : EReal)) (𝓝[<] T) <
        (matchedThreshold : EReal) := by
  constructor
  · intro join
    rw [(EReal.tendsto_coe.mpr (matched_limit h join r)).limsup_eq]
    exact EReal.coe_lt_coe_iff.mpr matchedThreshold_pos
  · intro small
    apply (matched_threshold_criterion h hr).mpr
    exact (eventually_lt_of_limsup_lt small).mono fun _ ht => EReal.coe_lt_coe_iff.mp ht

end
end APulso.CutFlow
