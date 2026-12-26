import APulso.Fresh
import APulso.CoastDistance
import APulso.SmallTail

/-! A small perturbation at a cut can grow by at most the reciprocal
of the discounted reference payoff. When the original endpoint is rest
the resulting loss in the fresh observable is quadratic. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Real
noncomputable section

/-- Closeness of the actual endpoint states for any common program.
The identities for all continuations identify where each program ends. -/
theorem program_distance (cs : List Instruction) (a b : State)
    (small : 3 * minusOne (a.val - b.val) < payoff cs b) :
    ∃ x y : State,
      (∀ ds, fresh (cs ++ ds) a = fresh ds x) ∧
      (∀ ds, fresh (cs ++ ds) b = fresh ds y) ∧
      payoff cs b * minusOne (x.val - y.val) ≤ minusOne (a.val - b.val) := by
  induction cs generalizing a b with
  | nil =>
    exact ⟨a,b,fun _ => rfl, fun _ => rfl,
      mul_le_of_le_one_left (minusOne_nonneg _) (payoff_le_one _ _)⟩
  | cons c cs ih =>
    cases c with
    | kick d =>
      have next := ih (addKick a d) (addKick b d) (by
        rw [payoff_kick] at small
        simpa only [addKick, add_sub_add_right_eq_sub] using small)
      obtain ⟨x,y,u,v,bound⟩ := next
      refine ⟨x,y,fun ds => ?_, fun ds => ?_, ?_⟩
      · rw [List.cons_append, fresh_kick, u]
      · rw [List.cons_append, fresh_kick, v]
      · rw [payoff_kick]
        simpa only [addKick, add_sub_add_right_eq_sub] using bound
    | coast t =>
      have hb : 0 < payoff (.coast t :: cs) b :=
        lt_of_le_of_lt (mul_nonneg (by norm_num) (minusOne_nonneg _)) small
      have ha : 0 < payoff (.coast t :: cs) a := by
        linarith only [small, (abs_le.mp (payoff_lipschitz (.coast t :: cs) a b)).1]
      have live (u : State) (pos : 0 < payoff (.coast t :: cs) u) :
          t ∈ (flowPrefix u).attained := by
        by_contra dead
        rw [payoff_coast_of_dead _ _ dead] at pos
        exact (lt_irrefl _ pos)
      have la := live a ha
      have lb := live b hb
      rw [payoff_coast_of_live _ _ lb] at small
      have paid := coast_distance a b la lb (small.trans_le
        (mul_le_of_le_one_right (exp_pos _).le (payoff_le_one _ _)))
      obtain ⟨x,y,u,v,bound⟩ := ih (PeriodicIVP.flow.value a t) (PeriodicIVP.flow.value b t) (by
        apply (mul_lt_mul_iff_right₀ (exp_pos (-flowAction b t))).mp
        rw [mul_left_comm]
        exact (mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ) ≤ 3)).trans_lt small)
      refine ⟨x,y,fun ds => ?_, fun ds => ?_, ?_⟩
      · rw [List.cons_append, fresh_coast_of_live _ _ la, u]
      · rw [List.cons_append, fresh_coast_of_live _ _ lb, v]
      · rw [payoff_coast_of_live _ _ lb, mul_assoc]
        exact (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans paid

namespace History
variable {a b : State}

/-- Replay a common suffix after insertion. The terminal velocity error
is controlled by the price of the extra kick and the original reading. -/
theorem edit_distance (w : History a b) (d : State) (i : ℕ)
    (small : 3 * minusOne d.val < w.reading) :
    ∃ x : State, (∀ ds, fresh (w.edited d i ++ ds) a = fresh ds x) ∧
      w.reading * minusOne (x.val - b.val) ≤ minusOne d.val := by
  let p := w.prefixAt i
  let cs := w.events.drop i
  have split : p.2.events = w.events.take i := prefixAt_events w i
  have join : p.2.events ++ cs = w.events := by rw [split]; exact List.take_append_drop i _
  have lower : w.reading ≤ payoff cs p.1 := by
    rw [← original, ← join, payoff_events]
    exact mul_le_of_le_one_left (payoff_nonneg _ _) p.2.weight_le_one
  have diff : (addKick p.1 d).val - p.1.val = d.val := add_sub_cancel_left _ _
  obtain ⟨x,y,u,v,bound⟩ := program_distance cs (addKick p.1 d) p.1
    (by rw [diff]; exact small.trans_le lower)
  have endpoint : y = b := by
    have test := v [.kick (cancel b)]
    rw [← p.2.fresh_events, ← List.append_assoc, join, w.fresh_events,
      fresh_kick, fresh_kick, fresh_nil, fresh_nil] at test
    have zero := (observable_eq_one_iff _).mp (test.symm.trans
      (observable_at_zero _ (show b.val + (cancel b).val = 0 by rw [cancel_val, add_neg_cancel])))
    change y.val + (cancel b).val = 0 at zero
    rw [cancel_val, ← sub_eq_add_neg, sub_eq_zero] at zero
    exact Subtype.ext zero
  subst y
  refine ⟨x,?_,?_⟩
  · intro ds
    rw [edited, ← split, List.append_assoc, fresh_events, List.cons_append, fresh_kick]
    exact u ds
  · rw [diff] at bound
    exact (mul_le_mul_of_nonneg_right lower (minusOne_nonneg _)).trans bound

/-- The initial and scheduled velocities may be arbitrary. Only the
original *terminal* field is required to be at rest. -/
theorem quadratic_edit (w : History a b) (h0 : b.val = 0) (d : State) (i : ℕ)
    (small : 3 * minusOne d.val < w.reading) :
    1 - fresh (w.edited d i) a ≤ 2 * (minusOne d.val / w.reading)^2 := by
  obtain ⟨x,ends,dist⟩ := w.edit_distance d i small
  rw [h0,sub_zero,mul_comm] at dist
  have pos := lt_of_le_of_lt (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (minusOne_nonneg _)) small
  have le := (le_div_iff₀ pos).mpr dist
  have h : minusOne d.val / w.reading ≤ 1/3 := (div_le_iff₀ pos).mpr (by linarith)
  have eq : fresh (w.edited d i) a = observable x := by simpa using ends []
  rw [eq]
  exact (quadratic_tail x (le.trans h)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (minusOne_nonneg _) le 2) (by norm_num))

end History
end
end APulso
