import APulso.Insertion

/-! Terminal switch-off without the action spent on the way there.
Comparing the two cancellation kicks controls the difference between
discounts. This lets us remove the discounts from a residual estimate. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set
noncomputable section

open scoped Classical in
/-- The observable at the endpoint of a finite program, extended by zero
if a requested coast is not attained. -/
def fresh : List Instruction → State → ℝ
  | [], a => observable a
  | .kick d :: cs, a => fresh cs (addKick a d)
  | .coast t :: cs, a =>
    if t ∈ (flowPrefix a).attained then fresh cs (PeriodicIVP.flow.value a t) else 0

@[simp] theorem fresh_nil (a : State) : fresh [] a = observable a := by rw [fresh]

@[simp] theorem fresh_kick (cs : List Instruction) (a d : State) :
    fresh (.kick d :: cs) a = fresh cs (addKick a d) := by rw [fresh]

theorem fresh_coast_of_live (cs : List Instruction) (a : State) {t : ℝ}
    (live : t ∈ (flowPrefix a).attained) :
    fresh (.coast t :: cs) a = fresh cs (PeriodicIVP.flow.value a t) := by
  rw [fresh, if_pos live]

theorem fresh_coast_of_dead (cs : List Instruction) (a : State) {t : ℝ}
    (dead : t ∉ (flowPrefix a).attained) : fresh (.coast t :: cs) a = 0 := by
  rw [fresh, if_neg dead]

theorem History.fresh_events {a b : State} (w : History a b) (cs : List Instruction) :
    fresh (w.events ++ cs) a = fresh cs b := by
  induction w generalizing cs with
  | start => rfl
  | @coast u w t ht ih =>
    rw [History.events, List.append_assoc, ih, List.singleton_append,
      fresh_coast_of_live _ _ ht]
  | kick w d ih =>
    rw [History.events, List.append_assoc, ih, List.singleton_append, fresh_kick]

theorem History.fresh_original {a b : State} (w : History a b) :
    fresh w.events a = observable b := by
  simpa using w.fresh_events []

variable {a b : State} {p q E : ℝ}

/-- Test the two endpoints with the kick cancelling each in turn.
The largest discounted reply at either endpoint equals its discount. -/
theorem probe_weight_gap (hp : 0 ≤ p) (hq : 0 ≤ q)
    (test : ∀ d, |p * observable (addKick a d) - q * observable (addKick b d)| ≤ E) :
    |p - q| ≤ E := by
  have cancelG (u : State) : observable (addKick u (cancel u)) = 1 := by
    apply observable_at_zero
    change u.val + (cancel u).val = 0
    rw [cancel_val, add_neg_cancel]
  have left := (abs_le.mp (test (cancel a))).2
  have right := (abs_le.mp (test (cancel b))).1
  rw [cancelG, mul_one] at left right
  rw [abs_le]
  constructor
  · have one : observable (addKick a (cancel b)) ≤ 1 := G_le_one _
    linarith only [right, mul_le_of_le_one_right hp one]
  · have one : observable (addKick b (cancel a)) ≤ 1 := G_le_one _
    linarith only [left, mul_le_of_le_one_right hq one]

/-- Removing the difference of the two weights costs at most one more
copy of the uniform error in the discounted replies. -/
theorem probe_fresh_gap (hp : 0 ≤ p) (hq : 0 ≤ q)
    (test : ∀ d, |p * observable (addKick a d) - q * observable (addKick b d)| ≤ E)
    (d : State) :
    p * |observable (addKick a d) - observable (addKick b d)| ≤ 2 * E := by
  have gap := probe_weight_gap hp hq test
  rw [← abs_of_nonneg hp, ← abs_mul, mul_sub, two_mul]
  apply (abs_sub_le _ (q * observable (addKick b d)) _).trans
  apply add_le_add (test d)
  have nn : 0 ≤ observable (addKick b d) := G_nonneg _
  rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg nn]
  exact (mul_le_of_le_one_right (abs_nonneg _) (G_le_one _)).trans gap

variable {v : ℝ → State} {f : ℝ → Coeffs} {H : ℝ}

/-- Any positive lower bound on the discounted reply also bounds the
discount itself from below. It therefore suffices to control the fresh
reply by the weighted residual along the reference path. -/
theorem ForcedOn.fresh_kick_residual {r : ℝ → ℝ} {m : ℝ}
    (hv : ForcedOn v f r H) (ht : 0 ≤ H) (d : State) (hm : 0 < m)
    (floor : m ≤ payoff [.coast H, .kick d] (v 0)) :
    m * |fresh [.coast H, .kick d] (v 0) - observable (addKick (v H) d)| ≤
      6 * ∫ t in 0..H, pathWeight (fun s => wiener (v s).val) t * r t := by
  have live : H ∈ (flowPrefix (v 0)).attained := by
    by_contra dead
    rw [payoff_coast_of_dead _ _ dead] at floor
    exact hm.not_ge floor
  let p := Real.exp (-flowAction (v 0) H)
  let q := pathWeight (fun s => wiener (v s).val)
  let b := PeriodicIVP.flow.value (v 0) H
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have low : m ≤ p := by
    rw [payoff_coast_of_live _ _ live] at floor
    exact floor.trans (mul_le_of_le_one_right hp (payoff_le_one _ _))
  have probes (z : State) :
      |p * observable (addKick b z) - q H * observable (addKick (v H) z)| ≤
          3 * ∫ t in 0..H, q t * r t := by
    have est := payoff_residual [.kick z] (v 0) v f r ht hv.regular hv.continuous_price
      hv.nonneg hv.equation hv.price
    rw [payoff_coast_of_live _ _ live] at est
    simpa only [p, q, b, sub_self, minusOne, negativeRow, Pi.zero_apply, norm_zero,
      mul_zero, tsum_zero, zero_add, payoff_kick,
      show ∀ a, payoff [] a = observable a from fun a => by rw [payoff]] using est
  rw [fresh_coast_of_live _ _ live, APulso.fresh_kick, fresh_nil]
  apply (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans
  have est := probe_fresh_gap hp (show 0 ≤ q H from (pathWeight_pos _ _).le) probes d
  exact est.trans (le_of_eq (by unfold q; ring))

/-- For a constant residual rate, dropping the reference discount
costs at most the duration times the rate. -/
theorem ForcedOn.discounted_price_le {R : ℝ} (hv : ForcedOn v f (fun _ => R) H) (ht : 0 ≤ H) :
    (∫ t in 0..H, pathWeight (fun s => wiener (v s).val) t * R) ≤ H*R := by
  have c := (path_masses hv.regular (fun t _ => (v t).property.1.1) (fun _ _ _ => rfl)).2.1
  have cp := (pathWeight_regular ht c).1
  calc
    _ ≤ ∫ _ in (0:ℝ)..H, R := by
      apply intervalIntegral.integral_mono_on ht
        ((cp.mul hv.continuous_price).intervalIntegrable_of_Icc ht) intervalIntegrable_const
      intro s hs
      apply mul_le_of_le_one_left (hv.nonneg _ hs)
      simpa only [pathWeight_zero] using
        pathWeight_antitone c (left_mem_Icc.mpr ht) hs hs.1
    _ = H * R := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- A uniform residual price and a discounted reply of at least one
eighth give a linear bound on the fresh terminal error. -/
theorem ForcedOn.fresh_kick {R : ℝ} (hv : ForcedOn v f (fun _ => R) H) (ht : 0 ≤ H)
    (d : State) (floor : 1/8 ≤ payoff [.coast H, .kick d] (v 0)) :
    |fresh [.coast H, .kick d] (v 0) - observable (addKick (v H) d)| ≤ 48 * H * R := by
  have bound := hv.discounted_price_le ht
  have est := hv.fresh_kick_residual ht d (by norm_num : (0:ℝ) < 1/8) floor
  linarith only [est, bound]

end
end APulso
