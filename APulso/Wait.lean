import APulso.Fresh

/-! A common wait after replay. Restart preserves the discounted floor
through the wait, so cancellation at the later cut has the same stability
constant as cancellation at the original one. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set
noncomputable section

/-- Extending an experiment by an unforced wait preserves its discounted answer. -/
theorem payoff_wait {s : ℝ} (hs : 0 ≤ s) (cs : List Instruction) (a : State) :
    payoff (cs ++ [.coast s]) a = payoff cs a := by
  induction cs generalizing a with
  | nil =>
    rw [List.nil_append]
    by_cases live : s ∈ (flowPrefix a).attained
    · rw [payoff_coast_of_live _ _ live, payoff, payoff, ← observable_restart a live]
    · rw [payoff_coast_of_dead _ _ live, payoff]
      apply le_antisymm (G_nonneg _)
      exact le_of_not_gt fun h => live ⟨hs, by simp [before, global_of_pos a h]⟩
  | cons c cs ih =>
    rw [List.cons_append]
    cases c with
    | kick d => rw [payoff_kick, payoff_kick, ih]
    | coast t =>
      by_cases live : t ∈ (flowPrefix a).attained
      · rw [payoff_coast_of_live _ _ live, payoff_coast_of_live _ _ live, ih]
      · rw [payoff_coast_of_dead _ _ live, payoff_coast_of_dead _ _ live]

theorem fresh_zero (cs : List Instruction) (a : State) :
    fresh (cs ++ [.coast 0]) a = fresh cs a := by
  induction cs generalizing a with
  | nil => rw [List.nil_append, fresh_coast_of_live _ _ (flowPrefix a).zero_mem,
      PeriodicIVP.flow.initial]
  | cons c cs ih =>
    rw [List.cons_append]
    cases c with
    | kick d => rw [fresh_kick, fresh_kick, ih]
    | coast t =>
      by_cases live : t ∈ (flowPrefix a).attained
      · rw [fresh_coast_of_live _ _ live, fresh_coast_of_live _ _ live, ih]
      · rw [fresh_coast_of_dead _ _ live, fresh_coast_of_dead _ _ live]

/-- Uniform control of future replies controls every later switch-off
value, under the same lower bound on the original discounted value. -/
theorem fresh_after_wait (a b : State) {m p q E s : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 0 < m) (floor : m ≤ p * observable a)
    (hb : 0 < observable b) (hs : 0 ≤ s)
    (test : ∀ cs, |p * payoff cs a - q * payoff cs b| ≤ E) :
    m * |fresh [.coast s] a - fresh [.coast s] b| ≤ 2 * E := by
  have ha := pos_of_mul_pos_right (hm.trans_le floor) hp
  have la : s ∈ (flowPrefix a).attained := ⟨hs, by simp [before, global_of_pos a ha]⟩
  have lb : s ∈ (flowPrefix b).attained := ⟨hs, by simp [before, global_of_pos b hb]⟩
  have pa := mul_nonneg hp (Real.exp_pos (-flowAction a s)).le
  have pb := mul_nonneg hq (Real.exp_pos (-flowAction b s)).le
  have low : m ≤ p * Real.exp (-flowAction a s) := floor.trans
    (mul_le_mul_of_nonneg_left (G_le_prefix _ la) hp)
  have probes (d : State) :
      |p * Real.exp (-flowAction a s) * observable (addKick (PeriodicIVP.flow.value a s) d) -
       q * Real.exp (-flowAction b s) * observable (addKick (PeriodicIVP.flow.value b s) d)| ≤ E := by
    have h := test [.coast s, .kick d]
    rw [payoff_coast_of_live _ _ la, payoff_coast_of_live _ _ lb, payoff_kick,
      payoff_kick, payoff, payoff, ← mul_assoc, ← mul_assoc] at h
    exact h
  rw [fresh_coast_of_live _ _ la, fresh_coast_of_live _ _ lb, fresh_nil, fresh_nil]
  apply (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans
  have zero (u : State) : addKick u (stateDifference a a) = u :=
    Subtype.ext (by simp [addKick, stateDifference])
  simpa only [zero] using probe_fresh_gap pa pb probes (stateDifference a a)

/-- Transport the residual estimate through an arbitrary common wait.
An error in the comparison field at the start of that wait is charged
once at its inverse-frequency distance. -/
theorem ForcedOn.fresh_wait {v : ℝ → State} {f : ℝ → Coeffs} {H R : ℝ}
    (hv : ForcedOn v f (fun _ => R) H) (ht : 0 ≤ H) (d b : State)
    (floor : 1/8 ≤ payoff [.coast H, .kick d] (v 0))
    {s : ℝ} (hs : 0 ≤ s) (hb : 0 < observable b) :
    |fresh [.coast H, .kick d, .coast s] (v 0) - fresh [.coast s] b| ≤
      48 * H * R + 48 * minusOne ((addKick (v H) d).val - b.val) := by
  have live : H ∈ (flowPrefix (v 0)).attained := by
    by_contra dead
    rw [payoff_coast_of_dead _ _ dead] at floor
    norm_num at floor
  let a := addKick (PeriodicIVP.flow.value (v 0) H) d
  let c := addKick (v H) d
  let p := Real.exp (-flowAction (v 0) H)
  let q := pathWeight (fun t => wiener (v t).val)
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hq : 0 ≤ q H := (pathWeight_pos _ _).le
  have upper : q H ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)))
  rw [payoff_coast_of_live _ _ live, payoff_kick, payoff] at floor
  have tests (cs : List Instruction) :
      |p * payoff cs a - q H * payoff cs b| ≤
        3 * (H * R) + 3 * minusOne (c.val - b.val) := by
    have cmp : |p * payoff cs a - q H * payoff cs c| ≤
        3 * ∫ t in 0..H, q t * R := by
      have h := payoff_residual (.kick d :: cs) (v 0) v f _ ht hv.regular
        hv.continuous_price hv.nonneg hv.equation hv.price
      rw [payoff_coast_of_live _ _ live] at h
      simpa only [p, a, q, c, payoff_kick, sub_self, minusOne, negativeRow, Pi.zero_apply,
        norm_zero, mul_zero, tsum_zero, zero_add] using h
    apply (abs_sub_le _ (q H * payoff cs c) _).trans
    apply add_le_add (cmp.trans
      (mul_le_mul_of_nonneg_left (hv.discounted_price_le ht) (by norm_num)))
    rw [← mul_sub, abs_mul, abs_of_nonneg hq]
    exact (mul_le_of_le_one_left (abs_nonneg _) upper).trans (payoff_lipschitz cs c b)
  have gap := fresh_after_wait a b hp hq (by norm_num : (0:ℝ) < 1/8) floor hb hs tests
  rw [fresh_coast_of_live _ _ live, APulso.fresh_kick]
  change |fresh [.coast s] a - fresh [.coast s] b| ≤ 48 * H * R + 48 * minusOne (c.val - b.val)
  linarith only [gap]

end
end APulso
