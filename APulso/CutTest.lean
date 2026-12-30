import APulso.CutCount
import APulso.CutJoin
import APulso.CutLoss

/-! The change on doubling the radius is a signed test for joining.
Use every positive integer radius. The gap is not an input. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

/-- Compare the two cuts at n+1 and twice n+1. -/
def changeAt (u : ℝ → State) (r T : ℝ) (n : ℕ) :=
  (∫ t in r..T, out (u t) (ball (n+1))) -
    (∫ t in r..T, out (u t) (ball (2*(n+1))))

private theorem expand_cut (h : Run u g s T) (hr : r ∈ Set.Ico s T) (F : Finset Lattice) :
    (∫ t in r..T, out (u t) F) = ∑ p ∈ F, ∫ t in r..T, out (u t) {p} := by
  have each (p) (_ : p ∈ F) := integrable h hr {p}
  simpa only [out, sum_singleton, sum_neg_distrib] using intervalIntegral.integral_finsetSum each

theorem change_eq (h : Run u g s T) (hr : r ∈ Set.Ico s T) (n : ℕ) :
    changeAt u r T n = (∑ p ∈ ringAt n, gain u r T p) -
      ∑ p ∈ ringAt n, loss u r T p := by
  have sub : ball (n+1) ⊆ ball (2*(n+1)) := by
    intro p hp
    rw [mem_ball] at hp ⊢
    exact hp.trans_le (Nat.cast_le.mpr (by omega))
  rw [changeAt,expand_cut h hr,expand_cut h hr,← neg_sub,
    ← sum_sdiff_eq_sub sub,← sum_neg_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold gain loss
  cases le_total (∫ t in r..T, out (u t) {p}) 0 with
  | inl e => rw [max_eq_left (neg_nonneg.mpr e),max_eq_right e,sub_zero]
  | inr e => rw [max_eq_right (neg_nonpos.mpr e),max_eq_left e,zero_sub]

theorem change_criterion (h : Run u g s T) (hr : r ∈ Set.Ico s T) :
    Joins u g s T ↔ Summable (changeAt u r T) := by
  have sm := (ring_sum (loss_nn u r T)).mpr (losses_linear h hr)
  rw [criterion h hr,← ring_sum (gain_nn u r T)]
  constructor
  · intro good
    exact (good.sub sm).congr fun n => (change_eq h hr n).symm
  · intro good
    refine (good.add sm).congr fun n => ?_
    simp only [change_eq h hr,sub_add_cancel]

theorem change_diverges (h : Run u g s T) (hr : r ∈ Set.Ico s T) (miss : ¬ Joins u g s T) :
    Tendsto (fun N => ∑ n ∈ range N, changeAt u r T n) atTop atTop := by
  have bad := mt (criterion h hr).mpr miss
  have high := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => sum_nonneg (s := ringAt n) fun p _ => gain_nn u r T p)).mp
      (mt (ring_sum (gain_nn u r T)).mp bad)
  have low := (ring_sum (loss_nn u r T)).mpr (losses_linear h hr)
  refine (high.atTop_add low.tendsto_sum_tsum_nat.neg).congr' (Eventually.of_forall fun N => ?_)
  simp only [change_eq h hr, sub_eq_add_neg, sum_add_distrib, sum_neg_distrib]

end
end APulso.CutFlow
