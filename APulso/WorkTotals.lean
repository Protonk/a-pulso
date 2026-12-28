import APulso.CompensatedWork
import APulso.Drawdown

/-! Compare the sum of all transfers with the amount lost by net donors.
Their difference measures how much is received and sent simultaneously.
Only totals enter the sufficient condition for direct help. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
noncomputable section

def incomingWork (u : State) (p : Lattice) := ∑' q, max (orderedWork u p q) 0
def outgoingWork (u : State) (p : Lattice) := ∑' q, max (-orderedWork u p q) 0
def grossWork (u : State) := ∑' p, outgoingWork u p

theorem outgoing_summable (u : State) :
    Summable (fun z : Lattice × Lattice => max (-orderedWork u z.1 z.2) 0) :=
  Summable.of_nonneg_of_le (fun _ => le_max_right ..)
    (fun _ => max_le (neg_le_abs _) (abs_nonneg _)) (orderedWork_summable u).abs

theorem work_difference (u : State) (p : Lattice) :
    incomingWork u p = outgoingWork u p + rowWork u p := by
  apply HasSum.tsum_eq
  refine (((outgoing_summable u).prod_factor p).hasSum.add
    (orderedWork_sum u p)).congr_fun ?_
  intro q
  simp only [max_def]
  split_ifs <;> linarith

theorem overlap_sum (u : State) :
    HasSum (fun p => min (incomingWork u p) (outgoingWork u p)) (grossWork u - drawdown u) := by
  refine ((outgoing_summable u).prod.hasSum.sub (drawdown_sum u)).congr_fun ?_
  intro p
  rw [work_difference]
  change min (outgoingWork u p + rowWork u p) (outgoingWork u p) =
    outgoingWork u p - max (-rowWork u p) 0
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem compensation_le_overlap (u : State) :
    compensation u ≤ grossWork u - drawdown u := by
  apply hasSum_le _ (compensated_summable u).prod.hasSum (overlap_sum u)
  intro p
  refine le_min (compensated_paid u p) ?_
  apply hasSum_le _ ((compensated_summable u).prod_factor p).hasSum
    ((outgoing_summable u).prod_factor p).hasSum
  intro q
  simp only [Function.uncurry,compensated]
  split <;> simp

def growingWork (u : State) := ∑' q, if 0 < gain u q then rowWork u q else 0

theorem growingWork_sum (u : State) :
    HasSum (fun q => if 0 < gain u q then rowWork u q else 0) (growingWork u) :=
  ((rowWork_sum_zero u).1.indicator {q | 0 < gain u q}).hasSum

theorem lost_on_nongrowing (u : State) :
    drawdown u ≤ growingWork u + slopeSize u := by
  apply hasSum_le _ (positive_work_sum u) ((growingWork_sum u).add (squares u 1 (by decide)))
  intro q
  rw [profile,pow_one,mul_pow]
  unfold gain
  have nn : 0 ≤ length q ^ 2 * ‖u.val q‖ ^ 2 := by positivity
  split
  · rename_i h
    exact max_le (le_add_of_nonneg_right nn) (by linarith)
  · rename_i h
    rw [zero_add]
    exact max_le (by linarith) (by positivity)

theorem cost_of_no_direct {u : State}
    (none : ∀ q, 0 < gain u q → ∀ k, rowWork u k < 0 → effect u k u.val q ≤ 0) :
    growingWork u ≤ uncoveredTotal u := by
  apply hasSum_le _ (growingWork_sum u) (uncovered_sum u)
  intro q
  unfold uncovered
  split
  · rename_i h
    apply le_max_of_le_left
    by_contra! lt
    obtain ⟨k,hk,helps⟩ := donor_of_sameSide_lt lt
    exact (none q h k hk).not_gt helps
  · exact le_rfl

theorem direct_of_totals {u : State} (more : grossWork u - drawdown u < growingWork u) :
    ∃ q, 0 < gain u q ∧ ∃ k, rowWork u k < 0 ∧ 0 < effect u k u.val q := by
  by_contra! none
  exact more.not_ge ((cost_of_no_direct none).trans
    ((uncovered_total_le u).trans (compensation_le_overlap u)))

theorem direct_of_drawdown {u : State} (more : grossWork u + slopeSize u < 2 * drawdown u) :
    ∃ q, 0 < gain u q ∧ ∃ k, rowWork u k < 0 ∧ 0 < effect u k u.val q :=
  direct_of_totals (by linarith only [more,lost_on_nongrowing u])

end
end APulso.Brocot
