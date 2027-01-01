import APulso.TradePrior
import APulso.CompanyPass

/-! At one date, retain the outsiders with positive net receipts after
excluding the company. Transfers between the retained rows cancel.
Other members of the original list can still supply them. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.SuccessorProcedure Finset
noncomputable section

variable {F W : Finset Lattice}

theorem outsideIn_sources_hasSum (v : State) (off : Disjoint W F) :
    let L := W.filter fun p => 0 < LineWork.work v p + exteriorWork v F 1 p
    HasSum (fun q => if q ∈ F ∪ L then (0:ℝ) else ∑ p ∈ L, edge v q p)
      (∑ p ∈ W, outsideIn v F p) := by
  intro L
  have apart : Disjoint L F := off.mono_left (filter_subset ..)
  have keep : ∑ p ∈ W, outsideIn v F p =
      ∑ p ∈ L, (LineWork.work v p + exteriorWork v F 1 p) := by
    unfold L
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold outsideIn
    split <;> rename_i h
    · exact max_eq_left h.le
    · exact max_eq_right (le_of_not_gt h)
  have flow : ∑ p ∈ L, exteriorWork v F 1 p = Trade.flow v L F := by
    refine sum_congr rfl fun p hp => ?_
    rw [exteriorWork,if_neg (disjoint_left.mp apart hp),one_mul]
  rw [keep,sum_add_distrib,flow,add_comm]
  simpa only [out,sub_neg_eq_add] using Trade.pass_in v apart

/-- The positive receipts on W equal the signed transfer into the
selected rows from the complement of both them and the company. -/
theorem outsideIn_sources (v : State) (off : Disjoint W F) :
    let L := W.filter fun p => 0 < LineWork.work v p + exteriorWork v F 1 p
    (∑ p ∈ W, outsideIn v F p) =
      ∑' q, if q ∈ F ∪ L then 0 else ∑ p ∈ L, edge v q p :=
  (outsideIn_sources_hasSum v off).tsum_eq.symm

end
end APulso.CutFlow
