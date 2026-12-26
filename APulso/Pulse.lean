import Toromi.LifetimeComparisonLaw

/-! A finite history records actual changes of state. At each endpoint the
observable answers what happens if the interventions end there. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section

/-- Admissibility and H⁵ regularity are closed under addition since Toromi's
`stateDifference` keeps both properties. -/
def addKick (u d : State) : State :=
  ⟨u.val + d.val, by
    let zero := stateDifference d d
    simpa only [zero, stateDifference, sub_self, zero_sub, sub_neg_eq_add] using
      (stateDifference u (stateDifference zero d)).property⟩

theorem kick_bound (u d : State) :
    |observable (addKick u d) - observable u| ≤ 3 * minusOne d.val := by
  simpa only [addKick, add_sub_cancel_left] using observable_lipschitz (addKick u d) u

/-- Each constructor appends one operation. The indices are the initial and
current states, so the next coast starts from the full post-kick field. -/
inductive History (a : State) : State → Type where
  | start : History a a
  | coast {u : State} (w : History a u) (t : ℝ) (ht : t ∈ (flowPrefix u).attained) :
      History a (PeriodicIVP.flow.value u t)
  | kick {u : State} (w : History a u) (d : State) : History a (addKick u d)

namespace History
variable {a b : State}

/-- Physical time spent coasting. -/
def elapsed : {b : State} → History a b → ℝ
  | _, .start => 0
  | _, .coast w t _ => w.elapsed + t
  | _, .kick w _ => w.elapsed

/-- Total velocity added by the interventions alone. -/
def impulse : {b : State} → History a b → Toromi.PeriodicStability.Coeffs
  | _, .start => 0
  | _, .coast w _ _ => w.impulse
  | _, .kick w d => w.impulse + d.val

/-- Sum of inverse-frequency kick sizes before discounting. -/
def kickMass : {b : State} → History a b → ℝ
  | _, .start => 0
  | _, .coast w _ _ => w.kickMass
  | _, .kick w d => w.kickMass + minusOne d.val

/-- Kicks take no physical time and contribute no action of their own. -/
def action : {b : State} → History a b → ℝ
  | _, .start => 0
  | _, @coast _ u w t _ => w.action + flowAction u t
  | _, .kick w _ => w.action

theorem action_nonneg (w : History a b) : 0 ≤ w.action := by
  induction w with
  | start => exact le_rfl
  | @coast u w t ht ih =>
    have h := (flowPrefix u).mono (flowPrefix u).zero_mem ht ht.1
    rw [(flowPrefix u).action_zero] at h
    exact add_nonneg ih h
  | kick _ _ ih => exact ih

def weight (w : History a b) : ℝ := Real.exp (-w.action)

theorem weight_pos (w : History a b) : 0 < w.weight := Real.exp_pos _

theorem weight_le_one (w : History a b) : w.weight ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr w.action_nonneg)

theorem weight_coast (w : History a b) (t : ℝ) (ht : t ∈ (flowPrefix b).attained) :
    (w.coast t ht).weight = w.weight * Real.exp (-flowAction b t) := by
  simp only [weight, action, neg_add, Real.exp_add]

theorem weight_kick (w : History a b) (d : State) : (w.kick d).weight = w.weight := rfl

/-- Sum a function of the incoming velocity and increment at each kick,
discounting by the weight accumulated *through that instant*. -/
def kickSum (f : State → State → ℝ) : {b : State} → History a b → ℝ
  | _, .start => 0
  | _, .coast w _ _ => w.kickSum f
  | _, @kick _ u w d => w.kickSum f + w.weight * f u d

/-- Discounted switch-off values are constant on coasts. Their changes
therefore telescope to the signed sum over kicks alone. -/
theorem balance (w : History a b) :
    w.weight * observable b - observable a =
      w.kickSum (fun u d => observable (addKick u d) - observable u) := by
  induction w with
  | start => simp [weight, action, kickSum]
  | @coast u w t ht ih =>
    rw [weight_coast, mul_assoc, ← observable_restart u ht, kickSum]
    exact ih
  | kick w d ih =>
    rw [weight_kick, kickSum, ← ih]
    ring

def variation (w : History a b) : ℝ :=
  w.kickSum (fun u d => |observable (addKick u d) - observable u|)

def cost (w : History a b) : ℝ :=
  3 * w.kickSum (fun _ d => minusOne d.val)

theorem cost_le_kickMass (w : History a b) : w.cost ≤ 3 * w.kickMass := by
  unfold cost
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  induction w with
  | start => exact le_rfl
  | coast _ _ _ ih => exact ih
  | kick w d ih =>
    exact add_le_add ih (mul_le_of_le_one_left (minusOne_nonneg _) w.weight_le_one)

theorem bound_by_variation (w : History a b) :
    |w.weight * observable b - observable a| ≤ w.variation := by
  rw [balance, variation]
  induction w with
  | start => simp [kickSum]
  | coast _ _ _ ih => exact ih
  | kick w d ih =>
    simp only [kickSum]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos w.weight_pos]
    exact add_le_add ih le_rfl

theorem variation_le_cost (w : History a b) : w.variation ≤ w.cost := by
  unfold variation cost
  induction w with
  | start => simp [kickSum]
  | coast _ _ _ ih => exact ih
  | @kick u w d ih =>
    simp only [kickSum, mul_add]
    apply add_le_add ih
    rw [mul_left_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (kick_bound u d) w.weight_pos.le

theorem bound (w : History a b) :
    |w.weight * observable b - observable a| ≤ w.cost :=
  w.bound_by_variation.trans w.variation_le_cost

end History
end
end APulso
