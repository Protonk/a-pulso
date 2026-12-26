import APulso.Insertion
import APulso.Transport

/-! A displacement of the insertion mark is priced using only the original
clock and action between the two marks. All intervening kicks commute. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section
variable {a b : State} {l m : ℝ}

/-- Coefficient of elapsed time in the comparison with parameter l > 0. -/
def timeRate (d : State) (l : ℝ) : ℝ :=
  3 * plusOne d.val + (5/2 + 5/(2*l)) * wiener d.val ^ 2

theorem timeRate_nonneg (d : State) (hl : 0 < l) : 0 ≤ timeRate d l := by
  have := plusOne_nonneg d.val
  unfold timeRate
  positivity

def meter (w : History a b) (d : State) (l : ℝ) (i : ℕ) : ℝ :=
  timeRate d l * (w.stamp i).1 + 5*l/2 * (w.stamp i).2

theorem edited_last (w : History a b) (d : State) {i : ℕ} (h : w.events.length ≤ i) :
    w.edited d i = w.events ++ [.kick d] := by
  rw [edited, List.take_of_length_le h, List.drop_of_length_le h]

private theorem beyond (w : History a b) (d : State) (cs : List Instruction)
    {i : ℕ} (h : w.events.length ≤ i) :
    |payoff (w.edited d i ++ cs) a - payoff (w.edited d (i+1) ++ cs) a| ≤
      w.meter d l (i+1) - w.meter d l i := by
  have h' := h.trans (Nat.le_succ i)
  rw [edited_last w d h, edited_last w d h', meter, meter, stamp_last w h,
      stamp_last w h', sub_self, sub_self, abs_zero]

private theorem stamp_coast (w : History a b) {t : ℝ} (ht : t ∈ (flowPrefix b).attained)
    {i : ℕ} (hi : i ≤ w.events.length) : (w.coast t ht).stamp i = w.stamp i := by
  rw [stamp, prefixAt, if_pos hi, stamp]

private theorem stamp_kick (w : History a b) (e : State)
    {i : ℕ} (hi : i ≤ w.events.length) : (w.kick e).stamp i = w.stamp i := by
  rw [stamp, prefixAt, if_pos hi, stamp]

private theorem step (w : History a b) (d : State) (hl : 0 < l) (cs : List Instruction)
    (i : ℕ) :
    |payoff (w.edited d i ++ cs) a - payoff (w.edited d (i+1) ++ cs) a| ≤
      w.meter d l (i+1) - w.meter d l i := by
  induction w generalizing cs with
  | start => exact beyond _ _ _ (Nat.zero_le _)
  | @coast u w t ht ih =>
    rcases lt_trichotomy i w.events.length with hi|hi|hi
    · have hs : i+1 ≤ w.events.length := hi
      simpa only [edited, events, List.take_append_of_le_length hi.le,
        List.take_append_of_le_length hs, List.drop_append_of_le_length hi.le,
        List.drop_append_of_le_length hs, List.append_assoc, List.cons_append,
        List.nil_append, meter, stamp_coast w ht hi.le, stamp_coast w ht hs]
        using ih (.coast t :: cs)
    · subst i
      have len : (w.coast t ht).events.length ≤ w.events.length + 1 := by simp [events]
      rw [edited_last _ _ len, meter, meter, stamp_last _ len]
      simp only [edited, events, List.take_left, List.drop_left, List.append_assoc,
        List.cons_append, List.nil_append, payoff_events, stamp_coast w ht le_rfl,
        stamp_last w le_rfl, elapsed, action, ← mul_sub,
        abs_mul, abs_of_pos (weight_pos _)]
      apply (mul_le_of_le_one_left (abs_nonneg _) w.weight_le_one).trans
      apply (commute_coast_param u d cs ht hl).trans
      unfold timeRate
      exact le_of_eq (by ring)
    · exact beyond _ _ _ (by simp only [events, List.length_append, List.length_singleton]; omega)
  | @kick u w e ih =>
    rcases lt_trichotomy i w.events.length with hi|hi|hi
    · have hs : i+1 ≤ w.events.length := hi
      simpa only [edited, events, List.take_append_of_le_length hi.le,
        List.take_append_of_le_length hs, List.drop_append_of_le_length hi.le,
        List.drop_append_of_le_length hs, List.append_assoc, List.cons_append,
        List.nil_append, meter, stamp_kick w e hi.le, stamp_kick w e hs]
        using ih (.kick e :: cs)
    · subst i
      have len : (w.kick e).events.length ≤ w.events.length + 1 := by simp [events]
      have comm : addKick (addKick u d) e = addKick (addKick u e) d :=
        Subtype.ext (add_right_comm _ _ _)
      rw [edited_last _ _ len, meter, meter, stamp_last _ len]
      simp only [edited, events, List.take_left, List.drop_left, List.append_assoc,
        List.cons_append, List.nil_append, payoff_events, stamp_kick w e le_rfl,
        stamp_last w le_rfl, elapsed, action, payoff_kick,
        comm, sub_self, abs_zero, le_refl]
    · exact beyond _ _ _ (by simp only [events, List.length_append, List.length_singleton]; omega)

/-- Telescope through all intervening operations with any common tail.
Both meter readings use just the unedited evolution. -/
theorem insertedQ_displacement_tail (w : History a b) (d : State) (hl : 0 < l)
    (tail : List Instruction) {i j : ℕ} (hij : i ≤ j) :
    |payoff (w.edited d i ++ tail) a - payoff (w.edited d j ++ tail) a| ≤
      w.meter d l j - w.meter d l i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    apply (abs_sub_le _ (payoff (w.edited d j ++ tail) a) _).trans
    exact (add_le_add ih (step w d hl tail j)).trans (le_of_eq (by ring))

theorem insertedQ_meter_tail (w : History a b) (d : State) (hl : 0 < l)
    (tail : List Instruction) (i j : ℕ) :
    |payoff (w.edited d i ++ tail) a - payoff (w.edited d j ++ tail) a| ≤
      |w.meter d l i - w.meter d l j| := by
  rcases le_total i j with h|h
  · rw [abs_sub_comm (w.meter d l i)]
    exact (w.insertedQ_displacement_tail d hl tail h).trans (le_abs_self _)
  · rw [abs_sub_comm (payoff (w.edited d i ++ tail) a)]
    exact (w.insertedQ_displacement_tail d hl tail h).trans (le_abs_self _)

theorem insertedQ_displacement (w : History a b) (d : State) (hl : 0 < l)
    {i j : ℕ} (hij : i ≤ j) :
    |w.insertedQ d i - w.insertedQ d j| ≤ w.meter d l j - w.meter d l i := by
  simpa only [List.append_nil, insertedQ] using w.insertedQ_displacement_tail d hl [] hij

theorem insertedQ_meter (w : History a b) (d : State) (hl : 0 < l) (i j : ℕ) :
    |w.insertedQ d i - w.insertedQ d j| ≤ |w.meter d l i - w.meter d l j| := by
  simpa only [List.append_nil, insertedQ] using w.insertedQ_meter_tail d hl [] i j

/-- On the common positive floor logarithmic loss costs at most a factor 1/m. -/
theorem log_gap {x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ (1/m) * |x-y| := by
  have one (s t : ℝ) (hs : m ≤ s) (ht : m ≤ t) :
      Real.log s - Real.log t ≤ (1/m) * |s-t| := by
    have ps := hm.trans_le hs
    have pt := hm.trans_le ht
    rw [← Real.log_div ps.ne' pt.ne', one_div, inv_mul_eq_div]
    refine (Real.log_le_sub_one_of_pos (div_pos ps pt)).trans ?_
    rw [div_sub_one pt.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) pt.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm ht)
  exact abs_sub_le_iff.mpr ⟨one x y hx hy, by rw [abs_sub_comm x]; exact one y x hy hx⟩

variable {w : History a b} {d : State}

theorem room.contrast_meter (r : w.room d m) (hm : 0 < m) (hl : 0 < l) (i j : ℕ) :
    |w.contrast d i - w.contrast d j| ≤ (1/m) * |w.meter d l i - w.meter d l j| := by
  rw [contrast, contrast, sub_sub_sub_cancel_right, neg_sub_neg, abs_sub_comm]
  exact (log_gap hm (r.inserted_floor i) (r.inserted_floor j)).trans
    (mul_le_mul_of_nonneg_left (w.insertedQ_meter d hl i j) (by positivity))

theorem room.contrast_move {e : State} (r : w.room d m) (s : w.room e m)
    (hm : 0 < m) (i : ℕ) :
    |w.contrast d i - w.contrast e i| ≤ (1/m) * (3 * minusOne (d.val - e.val)) := by
  rw [contrast, contrast, sub_sub_sub_cancel_right, neg_sub_neg, abs_sub_comm]
  exact (log_gap hm (r.inserted_floor i) (s.inserted_floor i)).trans
    (mul_le_mul_of_nonneg_left (w.move_kick d e i) (by positivity))

end
end APulso.History
