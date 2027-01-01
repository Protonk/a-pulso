import APulso.CutRight
import APulso.CutWitness

/-! The same finite rows that certify all later dates give a bound
on simultaneous rates at the split itself. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

theorem missed_matched (h : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧
      ∃ F : Finset Lattice, ε / (2 * Real.sqrt (T-t)) ≤ ∑ p ∈ F, matched u g r t p := by
  obtain ⟨ε,pos,freq⟩ := missed_witness h hr miss
  refine ⟨ε,pos,freq.mono ?_⟩
  rintro t ⟨rt,lt,F,all⟩
  exact ⟨rt,lt,F,matched_sum_lower h ⟨hr.1.trans rt.le,lt⟩ F all⟩

/-- The finite witness for a slope bound gives a simultaneous estimate
on the matched rates by taking a right limit after the deletion. -/
theorem joint_bound_of_slope (h : Run u g s T) {c : ℝ} (hc : 0 < c)
    (high : ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t)) :
    ∀ r ∈ Ico s T, ∀ R : ℝ,
      ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
        ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R →
          (∀ b, t < b → b < T →
            c/1000/16 * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F \ H, peakRow u r t b p) ∧
          c/1000/16 / (2 * Real.sqrt (T-t)) ≤ ∑ p ∈ F \ H, matched u g r t p := by
  refine fun r hr R => (witness_bound_of_slope h hc high r hr R).mono ?_
  rintro t ⟨rt,lt,F,all⟩
  exact ⟨rt,lt,F,fun H budget => ⟨all H budget,
    matched_sum_lower h ⟨hr.1.trans rt.le,lt⟩ _ (all H budget)⟩⟩

/-- After each allowed deletion the same finite set works both for
every later date and for the right slope at the middle date. -/
theorem missed_joint_bound (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∀ r ∈ Ico s T, ∀ R : ℝ,
      ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
        ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R →
          (∀ b, t < b → b < T →
            peakThreshold * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F \ H, peakRow u r t b p) ∧
          peakThreshold / (2 * Real.sqrt (T-t)) ≤ ∑ p ∈ F \ H, matched u g r t p :=
  joint_bound_of_slope h (by norm_num) (missed_slope_bound h miss)

theorem missed_joint_scale (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ico s T, ∀ R : ℝ,
      ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
        ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R →
          (∀ b, t < b → b < T →
            ε * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F \ H, peakRow u r t b p) ∧
          ε / (2 * Real.sqrt (T-t)) ≤ ∑ p ∈ F \ H, matched u g r t p :=
  ⟨peakThreshold, peakThreshold_pos, missed_joint_bound h miss⟩

theorem missed_matched_scale (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ico s T, ∀ R : ℝ,
      ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
        ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R →
          ε / (2 * Real.sqrt (T-t)) ≤ ∑ p ∈ F \ H, matched u g r t p := by
  obtain ⟨ε,pos,often⟩ := missed_joint_scale h miss
  refine ⟨ε,pos,fun r hr R => (often r hr R).mono ?_⟩
  rintro t ⟨rt,lt,F,all⟩
  exact ⟨rt,lt,F,fun H budget => (all H budget).2⟩

/-- At one and the same middle date every counted row gained by
nonlinear work, grew in squared length, and is now losing both ways. -/
theorem missed_many (h : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) (R : ℝ) :
    ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ G : Finset Lattice,
      R < G.card * Real.sqrt (T-t) ∧ ∀ p ∈ G, 0 < gain u r t p ∧
        ‖(u r).val p‖^2 < ‖(u t).val p‖^2 ∧ LineWork.work (u t) p < 0 ∧
        rowRate u g t p < 0 := by
  obtain ⟨ε,pos,often⟩ := missed_matched_scale h miss
  refine (often r hr R).mono ?_
  rintro t ⟨rt,lt,F,cap⟩
  let G := F.filter fun p => 0 < matched u g r t p
  refine ⟨rt,lt,G,?_,fun p hp => (matched_pos ..).mp (Finset.mem_filter.mp hp).2⟩
  by_contra! few
  have z : (∑ p ∈ F \ G, matched u g r t p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨mem,drop⟩ := Finset.mem_sdiff.mp hp
    exact le_antisymm (le_of_not_gt fun good => drop (Finset.mem_filter.mpr ⟨mem,good⟩))
      (matched_nn ..)
  have root := Real.sqrt_pos.mpr (sub_pos.mpr lt)
  exact (div_pos pos (mul_pos zero_lt_two root)).not_ge ((cap G few).trans_eq z)

end
end APulso.CutFlow
