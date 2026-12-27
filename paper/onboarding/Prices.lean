import APulso.Payoff

/-! Exercise after §1.2.6. Change the kicks one at a time, keeping
the prefix of the reference and the suffix of the edited run. -/

namespace APulso.Workshop
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl

/-- The second list is the reference. A coast discounts the remaining
price if attained. If it fails, no later kick contributes to the price. -/
inductive Prices : List Instruction → List Instruction → (State → ℝ) → Prop where
  | common (tail) : Prices tail tail (fun _ => 0)
  | coast {xs ys C} (t : ℝ) (rest : Prices xs ys C) :
      Prices (.coast t :: xs) (.coast t :: ys) (coastValue t C)
  | kick {xs ys C} (d e : State) (rest : Prices xs ys C) :
      Prices (.kick d :: xs) (.kick e :: ys)
        (fun a => 3 * minusOne (d.val - e.val) + C (addKick a e))

variable {xs ys : List Instruction} {C : State → ℝ}

theorem Prices.bound (change : Prices xs ys C) (a : State) :
    |payoff xs a - payoff ys a| ≤ C a := by
  induction change generalizing a with
  | common => simp
  | coast t _ ih =>
    by_cases live : t ∈ (flowPrefix a).attained
    · rw [payoff_coast_of_live _ _ live, payoff_coast_of_live _ _ live,
        coastValue_of_live _ live, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (ih _) (Real.exp_pos _).le
    · rw [payoff_coast_of_dead _ _ live, payoff_coast_of_dead _ _ live,
        coastValue_of_dead _ live, sub_self, abs_zero]
  | @kick xs ys C d e _ ih =>
    rw [payoff_kick, payoff_kick]
    -- Keep xs after replacing just d by the reference kick e.
    refine (abs_sub_le _ (payoff xs (addKick a e)) _).trans
      (add_le_add ?_ (ih (addKick a e)))
    simpa only [addKick, add_sub_add_left_eq_sub] using
      payoff_lipschitz xs (addKick a d) (addKick a e)

/-- Apply (3) with the edited list as the common test, then price all
kick differences from the attained reference state b. -/
theorem Prices.after_comparison (change : Prices xs ys C) {a b : State} {w p t E : ℝ}
    (hw : 0 ≤ w) (hp : 0 ≤ p)
    (comparison : |payoff (.coast t :: xs) a - p * payoff xs b| ≤ E) :
    |w * payoff (.coast t :: xs) a - w * (p * payoff ys b)| ≤ w * (E + p * C b) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left
    ((abs_sub_le _ (p * payoff xs b) _).trans (add_le_add comparison ?_)) hw
  rw [← mul_sub, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (change.bound b) hp

/-- Failure after the reference kick e removes the second price even
when the edited coast starting after d reaches t. -/
theorem missed_second_kick (a d e d₂ e₂ : State) (t : ℝ) (tail : List Instruction)
    (miss : t ∉ (flowPrefix (addKick a e)).attained) :
    |payoff (.kick d :: .coast t :: .kick d₂ :: tail) a -
      payoff (.kick e :: .coast t :: .kick e₂ :: tail) a| ≤ 3 * minusOne (d.val - e.val) := by
  have change := Prices.kick d e (.coast t (.kick d₂ e₂ (.common tail)))
  simpa only [coastValue_of_dead _ miss, add_zero] using change.bound a

end APulso.Workshop
