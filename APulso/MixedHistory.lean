import APulso.Mixed
import APulso.Restart
import APulso.Insertion

/-! Delay a freely evolving insertion across an entire attained history.
Kicks commute with the insertion. Each coast contributes only its own
share of the original action and the independent probe action. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Real
noncomputable section

private theorem combine {x y z p A B : ℝ} (hp : 0 ≤ p) (up : p ≤ 1)
    (first : |x - p * y| ≤ A) (second : |y - z| ≤ B) :
    |x - p * z| ≤ A + B := by
  apply (abs_sub_le _ (p*y) _).trans
  apply add_le_add first
  rw [← mul_sub, abs_mul, abs_of_nonneg hp]
  exact (mul_le_of_le_one_left (abs_nonneg _) up).trans second

/-- The original program can displace an independent unforced insertion.
The bound applies before any common suffix and does not require the edited
program to be attained. -/
theorem mixed {a b : State} (w : History a b) (d : State) (cs : List Instruction)
    {L : ℝ} (hd : w.elapsed ∈ (flowPrefix d).attained) (hL : 0 < L) :
    |payoff (w.events ++ cs) (addKick a d) -
      w.weight * exp (-flowAction d w.elapsed) *
        payoff cs (addKick b (PeriodicIVP.flow.value d w.elapsed))| ≤
      3 * (L * w.action + flowAction d w.elapsed / L) := by
  induction w generalizing cs with
  | start => simp [elapsed, weight, action, events, flowAction, PeriodicIVP.flow.initial]
  | @kick u w e ih =>
    have swap : addKick (addKick u (PeriodicIVP.flow.value d w.elapsed)) e =
        addKick (addKick u e) (PeriodicIVP.flow.value d w.elapsed) :=
      Subtype.ext (add_right_comm _ _ _)
    simpa only [events, List.append_assoc, List.singleton_append, elapsed, weight_kick,
      action, payoff_kick, swap] using ih (.kick e :: cs) hd
  | @coast u w t ht ih =>
    rw [elapsed] at hd
    obtain ⟨pre, tail, agree, act⟩ := split_coast d w.elapsed_nonneg ht.1 hd
    have up : w.weight * exp (-flowAction d w.elapsed) ≤ 1 :=
      (mul_le_of_le_one_right w.weight_pos.le (discount_le_one pre)).trans w.weight_le_one
    have step := combine (mul_nonneg w.weight_pos.le (exp_pos _).le) up
      (ih (.coast t :: cs) pre) (mixed_coast u _ cs ht tail hL)
    rw [events, List.append_assoc, List.singleton_append, weight_coast, elapsed, action,
      act, neg_add, exp_add, ← agree]
    convert step using 2 <;> ring

end
end APulso.History
