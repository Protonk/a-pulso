import APulso.Redistribution

/-! A single deletion measures the frequency moment. Deleting a
collection at once is a different experiment. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set
noncomputable section

/-- The two deleted rows have weight zero after centring. All other
changes can be read from the difference of the two work profiles. -/
theorem redistribution_removal (u : State) (k : Lattice) :
    redistribution u k = production u - production (omitRows (Rows.pair k) u) := by
  have h (v : State) :
      HasSum (fun q => (length q ^ 2 - length k ^ 2) * rowWork v q) (production v) := by
    have a : HasSum (fun q => length q ^ 2 * rowWork v q) (production v) :=
      (transfer_summable (w := fun q => length q ^ 2) (fun _ => ⟨sq_nonneg _,le_rfl⟩) v).hasSum
    have b : HasSum (rowWork v) 0 :=
      (rowWork_sum_zero v).1.hasSum_iff.mpr (rowWork_sum_zero v).2
    simpa only [sub_mul,mul_zero,sub_zero] using a.sub (b.mul_left (length k ^ 2))
  apply HasSum.tsum_eq
  refine ((h u).sub (h (omitRows (Rows.pair k) u))).congr_fun ?_
  intro q
  rw [weightedEffect,effect_presence,outsideReceipt]
  split
  · rename_i mem
    simp only [Rows.pair,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl <;> simp [MildState.length_neg]
  ring

theorem omission_continuousOn {v : ℝ → State} {I : Set ℝ}
    (h : ContinuousOn (fun t => hilbert3 (v t)) I) (S : Rows) :
    ContinuousOn (fun t => hilbert3 (omitRows S (v t))) I := by
  let keep (k : Lattice) : CVec →L[ℝ] CVec :=
    if k ∈ S.keys then 0 else ContinuousLinearMap.id ℝ CVec
  let mask : Hilbert →L[ℝ] Hilbert := lp.mapCLM 2 keep zero_le_one (fun k => by
    unfold keep
    split
    · simp
    exact ContinuousLinearMap.norm_id_le)
  apply (mask.continuous.comp_continuousOn h).congr
  intro t _
  apply lp.ext
  funext k
  change length k ^ 3 • (omitRows S (v t)).val k = keep k (length k ^ 3 • (v t).val k)
  simp only [omitRows_apply,keep]
  split <;> simp

theorem redistribution_continuousOn {v : ℝ → State} {I : Set ℝ}
    (h : ContinuousOn (fun t => hilbert3 (v t)) I) (k : Lattice) :
    ContinuousOn (fun t => redistribution (v t) k) I := by
  have hw : ∀ k : Lattice, 0 ≤ length k ^ 2 ∧ length k ^ 2 ≤ length k ^ 2 :=
    fun _ => ⟨sq_nonneg _,le_rfl⟩
  simp_rw [redistribution_removal]
  exact (transfer_continuousOn hw h).sub (transfer_continuousOn hw
    (omission_continuousOn h (Rows.pair k)))

theorem shrinks_of_zero_work {u : State} {k : Lattice}
    (active : redistribution u k ≠ 0) (zero : rowWork u k = 0) : gain u k < 0 := by
  have pos : 0 < ‖u.val k‖ := by
    by_contra! h
    have b := redistribution_bound u k
    rw [le_antisymm h (norm_nonneg _),zero_mul] at b
    exact active (abs_nonpos_iff.mp b)
  have nz : k ≠ 0 := by
    rintro rfl
    simp [u.property.1.1] at pos
  have len := zero_lt_one.trans_le (frequency_gap nz)
  rw [gain,zero]
  exact sub_neg.mpr (by positivity)

end
end APulso.Brocot
