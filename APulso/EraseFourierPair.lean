import APulso.PairMotion

/-! §1.13.1. To delete a Fourier pair from a velocity, use
`APulso.Brocot.omitRows (APulso.Brocot.Rows.pair k) u`. To retain
just that pair, use `keepRows (Rows.pair k) u` in the same namespace.
`APulso.Erase.pair` combines two pulses in §1.9.

Two other operations called `mask` have different inputs and outputs.
`APulso.Interference.Launch.mask` deletes the specified rows of a launch,
as `APulso.Interference.Launch.masked` proves. `APulso.MaskedCoast.mask`
keeps the specified transported inputs in the nonlinear sum at one
output. It makes no edit to the velocity. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set
noncomputable section

/-- Keep just the conjugate pairs in S. The discarded velocity is
`omitRows S u`. -/
def keepRows (S : Rows) (u : State) : State :=
  stateDifference u (omitRows S u)

theorem keepRows_apply (S : Rows) (u : State) (k : Lattice) :
    (keepRows S u).val k = if k ∈ S.keys then u.val k else 0 := by
  by_cases h : k ∈ S.keys <;> simp [keepRows, stateDifference, omitRows_apply, h]

theorem keepRows_pair (k : Lattice) (u : State) :
    (keepRows (Rows.pair k) u).val = pairPart k u.val := by
  funext q
  exact keepRows_apply ..

theorem omitRows_pair_apply (k : Lattice) (u : State) (q : Lattice) :
    (omitRows (Rows.pair k) u).val q = if q = k ∨ q = -k then 0 else u.val q := by
  simp [omitRows_apply, Rows.pair]

/-- A strict comparison of work on a surviving row is exactly the
hypothesis of `early_difference`. -/
theorem outsideReceipt_pos_iff (S : Rows) (u : State) (q : Lattice) :
    0 < outsideReceipt S u q ↔ q ∉ S.keys ∧ rowWork u q < rowWork (omitRows S u) q := by
  by_cases h : q ∈ S.keys <;> simp [outsideReceipt, h, sub_pos]

/-- Removing a pair receiving positive work raises the initial rate
on some occupied surviving row. Both coasts start with the same
coefficient there. The edited squared amplitude is strictly larger
for every sufficiently short positive wait, even if both shrink. -/
theorem single_row_difference (u : State) (k : Lattice) (positive : 0 < rowWork u k) :
    let v := omitRows (Rows.pair k) u
    ∃ q ∉ (Rows.pair k).keys, u.val q ≠ 0 ∧ v.val q = u.val q ∧ gain u q < gain v q ∧
      ∃ δ > (0:ℝ), ∀ t ∈ Ioc 0 δ, t ∈ (flowPrefix u).attained ∧ t ∈ (flowPrefix v).attained ∧
        ‖(PeriodicIVP.flow.value u t).val q‖^2 < ‖(PeriodicIVP.flow.value v t).val q‖^2 := by
  obtain ⟨q,hq,hwork⟩ := single_row_receipt u k positive
  have more := (outsideReceipt_pos_iff _ _ _).mpr ⟨hq,hwork⟩
  have same := (omitRows_apply (Rows.pair k) u q).trans (if_neg hq)
  refine ⟨q,hq,?_,same,?_,?_⟩
  · intro empty
    simp [rowWork, same, empty] at hwork
  · exact sub_pos.mp ((rate_change _ _ hq).symm ▸ more)
  obtain ⟨δ,hδ,early⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (early_difference _ _ more)
  exact ⟨δ,hδ,fun _ ht => early ht⟩

end
end APulso.Brocot
