import APulso.CutTally
import APulso.CutMatchedSquare

/-! Every individual finite list has finite squared integral. Uniformity
over the lists, with the closing date still attained, tests joining. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

/-- Each block retains at least the same positive amount, even when
the next block must come after the last closing date used. -/
theorem missed_tally (run : Run u g s T) (hr : r ∈ Ico s T)
    (miss : ¬ Joins u g s T) (B : ℝ) :
    ∃ b ∈ Ioo r T, ∃ F : Finset Lattice, B < ∫ q in r..b, (∑ p ∈ F, matched u g r q p)^2 := by
  refine tally_of_blocks run hr (by norm_num : 0 < ((1:ℝ)/8192/64000)^2) ?_ B
  intro a ha
  obtain ⟨t,⟨rt,lt,F,all⟩,at'⟩ := ((matched_square_blocks run (by norm_num)
    (missed_slope_bound run miss) hr 0).and_eventually
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha))).exists
  obtain ⟨tb,bt⟩ := quarterLeft_dates lt
  exact ⟨t,_,at'.1,rt.le,tb,bt,F,by simpa using (all ∅ (by simp)).le⟩

theorem tally_of_integrable (run : Run u g s T) (hr : r ∈ Ico s T)
    (fin : IntervalIntegrable (fun q => matchedRate u g r q ^ 2) volume r T) :
    ∃ B : ℝ, ∀ b ∈ Ioo r T, ∀ F : Finset Lattice,
      (∫ q in r..b, (∑ p ∈ F, matched u g r q p)^2) ≤ B := by
  refine ⟨∫ q in r..T, matchedRate u g r q ^ 2,fun b hb F => ?_⟩
  refine le_trans (intervalIntegral.integral_mono_on hb.1.le
    (matched_sum_sq_integrable run hr le_rfl hb.1.le hb.2 F)
    (matchedRate_sq_integrable_prefix run hr hb) ?_)
    (intervalIntegral.integral_mono_interval le_rfl hb.1.le hb.2.le
      (Eventually.of_forall fun _ => sq_nonneg _) fin)
  intro q _
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => matched_nn ..)
    ((matched_summable u g r q).sum_le_tsum F fun _ _ => matched_nn ..) 2

/-- Summing before squaring is essential here. Both the list and
the right endpoint can be chosen after the proposed bound. -/
theorem matched_tally_criterion (run : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ ∃ B : ℝ, ∀ b ∈ Ioo r T, ∀ F : Finset Lattice,
      (∫ q in r..b, (∑ p ∈ F, matched u g r q p)^2) ≤ B := by
  constructor
  · exact fun join => tally_of_integrable run hr (matchedRate_sq_integrable_of_join run hr join)
  · rintro ⟨B,bound⟩
    by_contra miss
    obtain ⟨b,hb,F,large⟩ := missed_tally run hr miss B
    exact large.not_ge (bound b hb F)

/-- The full matched rate belongs to L² in time exactly on joined runs. -/
theorem matched_square_criterion (run : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ IntervalIntegrable (fun q => matchedRate u g r q ^ 2) volume r T :=
  ⟨matchedRate_sq_integrable_of_join run hr,
    fun fin => (matched_tally_criterion run hr).mpr (tally_of_integrable run hr fin)⟩

end
end APulso.CutFlow
