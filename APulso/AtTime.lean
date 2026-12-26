import APulso.Insertion

/-! Insert a kick at a physical clock, splitting the containing coast.
At a shared clock the new kick precedes the old ones. The choice of
order at that clock leaves every subsequent payoff unchanged. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
noncomputable section
variable {a b : State}

/-- Insert at a clock in [0, elapsed]. At the right endpoint of a
positive coast we retain a final coast of duration zero. -/
def editedAt : {b : State} → History a b → State → ℝ → List Instruction
  | _, .start, d, _ => [.kick d]
  | _, .kick w e, d, t => w.editedAt d t ++ [.kick e]
  | _, .coast w h _, d, t =>
    if t ≤ w.elapsed then w.editedAt d t ++ [.coast h]
    else w.events ++ [.coast (t - w.elapsed), .kick d, .coast (h - (t - w.elapsed))]

theorem payoff_zero_coast (cs : List Instruction) (u : State) :
    payoff (.coast 0 :: cs) u = payoff cs u := by
  rw [payoff_coast_of_live _ _ (flowPrefix u).zero_mem, PeriodicIVP.flow.initial,
    show flowAction u 0 = 0 from (flowPrefix u).action_zero, neg_zero, Real.exp_zero, one_mul]

/-- Inserting at the terminal clock acts as appending the kick. This
remains true with any number of trailing kicks and zero coasts. -/
theorem payoff_editedAt_end (w : History a b) (d : State) (tail : List Instruction) :
    payoff (w.editedAt d w.elapsed ++ tail) a =
      payoff (w.events ++ .kick d :: tail) a := by
  induction w generalizing tail with
  | start => rfl
  | @kick u w e ih =>
    have swap : addKick (addKick u d) e = addKick (addKick u e) d :=
      Subtype.ext (add_right_comm _ _ _)
    rw [elapsed, editedAt, events, List.append_assoc, List.singleton_append, ih,
      List.append_assoc, List.singleton_append, payoff_events, payoff_events]
    simp only [payoff_kick, swap]
  | @coast u w t ht ih =>
    rcases ht.1.eq_or_lt with zero | pos
    · subst t
      rw [elapsed, add_zero, editedAt, if_pos le_rfl, events,
        List.append_assoc, List.singleton_append, ih, List.append_assoc,
        List.singleton_append, payoff_events, payoff_events, payoff_kick,
        payoff_zero_coast, payoff_zero_coast, payoff_kick]
    rw [elapsed, editedAt, if_neg (not_le.mpr (lt_add_of_pos_right _ pos)),
      add_sub_cancel_left, sub_self, events]
    simp only [List.append_assoc, List.cons_append, List.nil_append, payoff_events,
      payoff_coast_of_live _ _ ht, payoff_kick, payoff_zero_coast]

private theorem payoff_last (w : History a b) (d : State) {i : ℕ}
    (hi : w.events.length ≤ i) (tail : List Instruction) :
    payoff (w.editedAt d (w.stamp i).1 ++ tail) a = payoff (w.edited d i ++ tail) a := by
  rw [stamp_last w hi, payoff_editedAt_end, edited,
    List.take_of_length_le hi, List.drop_of_length_le hi, List.append_assoc,
    List.singleton_append]

/-- All numbered cuts at one physical time give the same answer to
every continuation test, even if a coast in the edited program fails. -/
theorem payoff_editedAt_stamp (w : History a b) (d : State) (i : ℕ) (tail : List Instruction) :
    payoff (w.editedAt d (w.stamp i).1 ++ tail) a = payoff (w.edited d i ++ tail) a := by
  induction w generalizing tail with
  | start => exact payoff_last _ _ (Nat.zero_le _) _
  | coast w t ht ih =>
    by_cases hi : i ≤ w.events.length
    · have same : (w.coast t ht).stamp i = w.stamp i := by
        rw [stamp, prefixAt, if_pos hi, stamp]
      rw [same, editedAt, if_pos (w.stamp_bounds i).1.2]
      simpa only [edited, events, List.take_append_of_le_length hi,
        List.drop_append_of_le_length hi, List.append_assoc, List.cons_append, List.nil_append]
        using ih (.coast t :: tail)
    exact payoff_last _ _ (by simp [events]; omega) _
  | kick w e ih =>
    by_cases hi : i ≤ w.events.length
    · have same : (w.kick e).stamp i = w.stamp i := by
        rw [stamp, prefixAt, if_pos hi, stamp]
      rw [same, editedAt]
      simpa only [edited, events, List.take_append_of_le_length hi,
        List.drop_append_of_le_length hi, List.append_assoc, List.cons_append, List.nil_append]
        using ih (.kick e :: tail)
    exact payoff_last _ _ (by simp [events]; omega) _

end
end APulso.History
