import APulso.CutRightWitness

/-! The closing date disappears. Only the integrated work on the earlier
interval and the two rates at the attained middle date enter this test. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r t : ℝ}

def matchedRate (u g : ℝ → State) (r t : ℝ) : ℝ :=
  ∑' p, matched u g r t p

theorem matched_summable (u g : ℝ → State) (r t : ℝ) :
    Summable (matched u g r t) :=
  summable_of_sum_le (c := 2 * energy (u t) * plusOne (u t).val) (matched_nn u g r t)
    (fun F => (Finset.sum_le_sum fun p _ => matched_le u g r t p).trans
      (absolute_work_le _ F))

theorem matchedRate_le (u g : ℝ → State) (r t : ℝ) :
    matchedRate u g r t ≤ 2 * energy (u t) * plusOne (u t).val :=
  Real.tsum_le_of_sum_le (matched_nn u g r t) (fun F =>
    (Finset.sum_le_sum fun p _ => matched_le u g r t p).trans (absolute_work_le _ F))

theorem matched_limit (h : Run u g s T) (join : Joins u g s T) (r : ℝ) :
    Tendsto (fun t => Real.sqrt (T-t) * matchedRate u g r t) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨v,agree,arc⟩ := join
  have c := (path_masses arc.regular (fun q _ => (v q).property.1.1)
    (fun _ _ _ => rfl)).2.2
  have price := ((RelayLate.energy_cont arc).const_mul 2).mul c
  obtain ⟨C,upper⟩ := isCompact_Icc.bddAbove_image price
  have idt : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have lim : Tendsto (fun t => Real.sqrt (T-t) * C) (𝓝[<] T) (𝓝 0) := by
    simpa using (idt.const_sub T).sqrt.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun t =>
      mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg (matched_nn u g r t))) ?_
  filter_upwards [Ico_mem_nhdsLT h.lt] with t ht
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (matchedRate_le ..).trans ?_
  rw [← agree ht]
  exact upper (mem_image_of_mem _ (Ico_subset_Icc_self ht))

/-- Both dates in the test have been attained. -/
theorem matched_criterion (h : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔
      Tendsto (fun t => Real.sqrt (T-t) * matchedRate u g r t) (𝓝[<] T) (𝓝 0) := by
  refine ⟨fun join => matched_limit h join r, fun zero => ?_⟩
  by_contra miss
  obtain ⟨ε,pos,many⟩ := missed_matched h hr miss
  obtain ⟨t,⟨_,lt,F,bound⟩,low⟩ :=
    (many.and_eventually (zero.eventually (gt_mem_nhds (half_pos pos)))).exists
  have rp := Real.sqrt_pos.mpr (sub_pos.mpr lt)
  have le : ε / (2 * Real.sqrt (T-t)) ≤ matchedRate u g r t :=
    bound.trans ((matched_summable u g r t).sum_le_tsum F (fun _ _ => matched_nn ..))
  linarith only [low,(div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (T-t))).mp le]

end
end APulso.CutFlow
