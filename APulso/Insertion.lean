import APulso.Payoff

/-! A cut is specified by the number of original instructions already taken.
Indices past the end denote the last cut. Insertion keeps every old coast
and signed kick, including those at the same physical time. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section
variable {a b : State}

theorem payoff_events (w : History a b) (cs : List Instruction) :
    payoff (w.events ++ cs) a = w.weight * payoff cs b := by
  induction w generalizing cs with
  | start => simp [events, weight, action]
  | @coast u w t ht ih =>
    rw [events, List.append_assoc, ih, List.singleton_append,
      payoff_coast_of_live _ u ht, weight_coast, mul_assoc]
  | kick w d ih =>
    rw [events, List.append_assoc, ih, List.singleton_append, payoff_kick, weight_kick]

/-- Positivity of the zero extension rules out failure in the public answer. -/
theorem getD_future (w : History a b) (cs : List Instruction) :
    (w.future cs).getD 0 = w.weight * payoff cs b := by
  induction cs generalizing b with
  | nil => rw [future, payoff]; rfl
  | cons c cs ih =>
    cases c with
    | kick d => rw [future, ih, weight_kick, payoff_kick]
    | coast t =>
      rw [future]
      split
      next live => rw [ih, weight_coast, mul_assoc, payoff_coast_of_live _ b live]
      next dead => rw [payoff_coast_of_dead _ b dead, mul_zero, Option.getD_none]

theorem start_future_of_pos (cs : List Instruction) (pos : 0 < payoff cs a) :
    (start (a := a)).future cs = some (payoff cs a) := by
  have h := (start (a := a)).getD_future cs
  simp only [weight, action, neg_zero, Real.exp_zero, one_mul] at h
  cases eq : (start (a := a)).future cs with
  | none => rw [eq, Option.getD_none] at h; exact (pos.ne h).elim
  | some x => rw [eq, Option.getD_some] at h; exact congrArg some h

/-- The actual history up to a cut. -/
def prefixAt : {b : State} → History a b → ℕ → Σ u, History a u
  | _, .start, _ => ⟨_, .start⟩
  | _, .coast w t ht, i =>
    if i ≤ w.events.length then w.prefixAt i else ⟨_, w.coast t ht⟩
  | _, .kick w d, i =>
    if i ≤ w.events.length then w.prefixAt i else ⟨_, w.kick d⟩

theorem prefixAt_last (w : History a b) {i : ℕ} (h : w.events.length ≤ i) :
    w.prefixAt i = ⟨b,w⟩ := by
  cases w with
  | start => rfl
  | coast w t ht | kick w t =>
    simp only [events, List.length_append, List.length_singleton] at h
    rw [prefixAt, if_neg (by omega)]

theorem prefixAt_events (w : History a b) (i : ℕ) :
    (w.prefixAt i).2.events = w.events.take i := by
  induction w with
  | start => simp [prefixAt, events]
  | coast w t ht ih | kick w t ih =>
    by_cases h : i ≤ w.events.length
    · rw [prefixAt, if_pos h, ih, events, List.take_append_of_le_length h]
    · rw [prefixAt, if_neg h, events, List.take_of_length_le (by simp; omega)]

def stamp (w : History a b) (i : ℕ) : ℝ × ℝ :=
  ((w.prefixAt i).2.elapsed, (w.prefixAt i).2.action)

theorem stamp_last (w : History a b) {i : ℕ} (h : w.events.length ≤ i) :
    w.stamp i = (w.elapsed,w.action) := by rw [stamp, prefixAt_last w h]

theorem elapsed_nonneg (w : History a b) : 0 ≤ w.elapsed := by
  induction w with
  | start => exact le_rfl
  | coast w t ht ih => exact add_nonneg ih ht.1
  | kick _ _ ih => exact ih

theorem stamp_bounds (w : History a b) (i : ℕ) :
    (0 ≤ (w.stamp i).1 ∧ (w.stamp i).1 ≤ w.elapsed) ∧
    (0 ≤ (w.stamp i).2 ∧ (w.stamp i).2 ≤ w.action) := by
  suffices h : (w.stamp i).1 ≤ w.elapsed ∧ (w.stamp i).2 ≤ w.action from
    ⟨⟨elapsed_nonneg _, h.1⟩, ⟨action_nonneg _, h.2⟩⟩
  unfold stamp
  induction w with
  | start => exact ⟨le_rfl,le_rfl⟩
  | @coast u w t ht ih =>
    rw [prefixAt]
    by_cases hi : i ≤ w.events.length
    · rw [if_pos hi]
      have h := (flowPrefix u).mono (flowPrefix u).zero_mem ht ht.1
      rw [(flowPrefix u).action_zero] at h
      exact ⟨ih.1.trans (le_add_of_nonneg_right ht.1), ih.2.trans (le_add_of_nonneg_right h)⟩
    · rw [if_neg hi]
      exact ⟨le_rfl,le_rfl⟩
  | kick w d ih =>
    rw [prefixAt]
    by_cases hi : i ≤ w.events.length
    · rw [if_pos hi]
      exact ih
    · rw [if_neg hi]
      exact ⟨le_rfl,le_rfl⟩

def edited (w : History a b) (d : State) (i : ℕ) : List Instruction :=
  w.events.take i ++ .kick d :: w.events.drop i

def reading (w : History a b) : ℝ := w.weight * observable b

def insertedQ (w : History a b) (d : State) (i : ℕ) : ℝ :=
  payoff (w.edited d i) a

/-- The replayed loss minus the original loss. Use under a positive floor. -/
def contrast (w : History a b) (d : State) (i : ℕ) : ℝ :=
  -Real.log (w.insertedQ d i) - -Real.log w.reading

theorem original (w : History a b) : payoff w.events a = w.reading := by
  simpa only [List.append_nil, payoff, reading] using w.payoff_events []

theorem move_kick (w : History a b) (d e : State) (i : ℕ) :
    |w.insertedQ d i - w.insertedQ e i| ≤ 3 * minusOne (d.val - e.val) := by
  let p := w.prefixAt i
  have split : p.2.events = w.events.take i := prefixAt_events w i
  rw [insertedQ, insertedQ, edited, edited, ← split, payoff_events, payoff_events,
    ← mul_sub, abs_mul, abs_of_pos (weight_pos _), payoff_kick, payoff_kick]
  apply (mul_le_of_le_one_left (abs_nonneg _) p.2.weight_le_one).trans
  simpa only [addKick, add_sub_add_left_eq_sub] using
    payoff_lipschitz (w.events.drop i) (addKick p.1 d) (addKick p.1 e)

/-- A kick at any earlier mark costs at most its usual price, even after
replaying the entire common suffix. -/
theorem insertion_bound (w : History a b) (d : State) (i : ℕ) :
    |w.insertedQ d i - w.reading| ≤ 3 * minusOne d.val := by
  let p := w.prefixAt i
  have split : p.2.events = w.events.take i := prefixAt_events w i
  have base : w.reading = p.2.weight * payoff (w.events.drop i) p.1 := by
    rw [← payoff_events, split, List.take_append_drop, original]
  rw [insertedQ, edited, ← split, payoff_events, base, ← mul_sub, abs_mul,
    abs_of_pos (weight_pos _), payoff_kick]
  apply (mul_le_of_le_one_left (abs_nonneg _) p.2.weight_le_one).trans
  simpa only [addKick, add_sub_cancel_left] using
    payoff_lipschitz (w.events.drop i) (addKick p.1 d) p.1

/-- A sufficient condition expressed entirely in the original terminal
reading and the size of the prospective insertion. -/
def room (w : History a b) (d : State) (m : ℝ) : Prop :=
  m + 3 * minusOne d.val ≤ w.reading

theorem room_of_budget (w : History a b) (d : State) {m : ℝ}
    (budget : 3 * (w.kickMass + minusOne d.val) ≤ observable a - m) : w.room d m := by
  unfold room reading
  linarith only [(abs_le.mp w.bound).1, w.cost_le_kickMass, budget]

variable {w : History a b} {d : State} {m : ℝ}

theorem room.original_floor (r : w.room d m) : m ≤ w.reading :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) (minusOne_nonneg _))).trans r

theorem room.inserted_floor (r : w.room d m) (i : ℕ) : m ≤ w.insertedQ d i := by
  unfold room at r
  linarith only [r, (abs_le.mp (w.insertion_bound d i)).1]

theorem room.attained (r : w.room d m) (hm : 0 < m) (i : ℕ) :
    (start (a := a)).future (w.edited d i) = some (w.insertedQ d i) :=
  start_future_of_pos _ (hm.trans_le (r.inserted_floor i))

theorem room.action_le (r : w.room d m) (hm : 0 < m) : w.action ≤ -Real.log m := by
  have h : m ≤ w.weight := r.original_floor.trans
    (mul_le_of_le_one_right w.weight_pos.le (G_le_one _))
  have hl := Real.log_le_log hm h
  rw [weight, Real.log_exp] at hl
  linarith

theorem room.contrast_le (r : w.room d m) (hm : 0 < m) (i : ℕ) :
    |w.contrast d i| ≤ -Real.log m := by
  have hi := r.inserted_floor i
  have ho := r.original_floor
  have ho1 : w.reading ≤ 1 := by rw [← original]; exact payoff_le_one _ _
  have hi1 : w.insertedQ d i ≤ 1 := payoff_le_one _ _
  rw [contrast, abs_le]
  constructor <;> linarith only [Real.log_le_log hm hi, Real.log_le_log hm ho,
    Real.log_nonpos (hm.le.trans hi) hi1, Real.log_nonpos (hm.le.trans ho) ho1]

end
end APulso.History
