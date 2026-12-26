import APulso.Accuracy
import APulso.Drift

/-! The receiver can answer a late insertion question from the message and
a bin of the chosen clock alone. With access to the original accumulated
action one can use a second table in 'meter_memory'. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section
variable {a b d : State} {w : History a b} {m ε T l : ℝ}

theorem room.meter_bounds (r : w.room d m) (hm : 0 < m) (ht : w.elapsed ≤ T)
    (hl : 0 < l) (i : ℕ) :
    0 ≤ w.meter d l i ∧ w.meter d l i ≤ timeRate d l * T + 5*l/2 * (-Real.log m) := by
  obtain ⟨⟨t, t'⟩,u,u'⟩ := w.stamp_bounds i
  have nn := timeRate_nonneg d hl
  exact ⟨add_nonneg (mul_nonneg nn t) (mul_nonneg (by positivity) u),
    add_le_add (mul_le_mul_of_nonneg_left (t'.trans ht) nn)
      (mul_le_mul_of_nonneg_left (u'.trans (r.action_le hm)) (by positivity))⟩

/-- Choose the action coefficient so that even the entire action of
the original run costs at most half the allowed oscillation. -/
def trade (m ε : ℝ) := m * ε / (5 * (1 + |Real.log m|))

theorem trade_pos (hm : 0 < m) (he : 0 < ε) : 0 < trade m ε := by
  unfold trade
  positivity

theorem trade_bound (hm : 0 < m) (he : 0 < ε) :
    5 * trade m ε / 2 * (-Real.log m) ≤ m * ε / 2 := by
  have h := trade_pos hm he
  calc
    _ ≤ 5 * trade m ε / 2 * (1 + |Real.log m|) :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (le_add_of_nonneg_left zero_le_one))
        (by positivity)
    _ = _ := by unfold trade; field_simp

/-- Every cut in this bin will share the same decoded answer. -/
def clockBin (d : State) (T m ε t : ℝ) :=
  let c := timeRate d (trade m ε)
  floorBin (c*T) (m*ε/2) (c*t)

theorem room.clock_oscillation (r : w.room d m) (hm : 0 < m) (he : 0 < ε)
    (ht : w.elapsed ≤ T) {i j : ℕ}
    (same : clockBin d T m ε (w.stamp i).1 = clockBin d T m ε (w.stamp j).1) :
    |w.contrast d i - w.contrast d j| ≤ ε := by
  let c := timeRate d (trade m ε)
  let k := 5 * trade m ε / 2
  have hp := trade_pos hm he
  have nn : 0 ≤ c := timeRate_nonneg d hp
  have hk : 0 ≤ k := by unfold k; positivity
  have time (n : ℕ) : 0 ≤ c * (w.stamp n).1 ∧ c * (w.stamp n).1 ≤ c*T :=
    ⟨mul_nonneg nn (w.stamp_bounds n).1.1,
     mul_le_mul_of_nonneg_left ((w.stamp_bounds n).1.2.trans ht) nn⟩
  have t := abs_sub_le_of_floorBin_eq (by positivity : 0 < m*ε/2) (time i) (time j) same
  have act (n : ℕ) : 0 ≤ k * (w.stamp n).2 ∧ k * (w.stamp n).2 ≤ m * ε / 2 :=
    ⟨mul_nonneg hk (w.stamp_bounds n).2.1,
     (mul_le_mul_of_nonneg_left ((w.stamp_bounds n).2.2.trans (r.action_le hm)) hk).trans
       (trade_bound hm he)⟩
  apply (r.contrast_meter hm hp i j).trans
  rw [one_div, inv_mul_le_iff₀ hm, abs_le]
  unfold meter
  dsimp [c, k] at t act
  constructor <;> linarith only [(abs_le.mp t).1, (abs_le.mp t).2,
    (act i).1, (act i).2, (act j).1, (act j).2]

/-- Message length for a reader given only the time bin. -/
def clockBits (d : State) (T m ε : ℝ) : ℕ :=
  binBits (⌊timeRate d (trade m ε) * T / (m*ε/2)⌋₊ + 1) (-Real.log m) ε

variable {H I R : Type*} {endState : H → State}

/-- The whole family can use one decoder. There is no input for the
number of instructions, the original field at a mark, or even the record
of other marks. The mark chosen after erasure supplies just a clock bin. -/
theorem clock_memory (w : ∀ h, History a (endState h)) (d : State)
    (hm : 0 < m) (he : 0 < ε) (duration : ∀ h, (w h).elapsed ≤ T)
    (margin : ∀ h, (w h).room d m) :
    ReadAt (fun h i => clockBin d T m ε ((w h).stamp i).1)
      (fun h => (w h).contrast d) ε (clockBits d T m ε) := by
  have scheme := readAt_of_bins (answer := fun h => (w h).contrast d)
    (fun h i => clockBin d T m ε ((w h).stamp i).1) he
    (fun h => (margin h).contrast_le hm)
    (fun h _ _ => (margin h).clock_oscillation hm he (duration h))
  simpa only [Fintype.card_fin, clockBits] using scheme

/-- A record giving the physical times of the requested marks suffices.
The family can use arbitrary mark indices, different for each history. -/
theorem insertion_memory (w : ∀ h, History a (endState h)) (d : State)
    (mark : H → I → ℕ) (record : H → R)
    (visible : ∀ h g, record h = record g →
      ∀ i, ((w h).stamp (mark h i)).1 = ((w g).stamp (mark g i)).1)
    (hm : 0 < m) (he : 0 < ε) (duration : ∀ h, (w h).elapsed ≤ T)
    (budget : ∀ h, 3 * ((w h).kickMass + minusOne d.val) ≤ observable a - m) :
    ApproxWithBits record (fun h i => (w h).contrast d (mark h i)) ε (clockBits d T m ε) := by
  obtain ⟨send, read, ok⟩ := clock_memory w d hm he duration
    (fun h => (w h).room_of_budget d (budget h))
  let key (h : H) (i : I) := clockBin d T m ε ((w h).stamp (mark h i)).1
  apply ReadAt.of_visible (key := key)
  · exact ⟨send,read,fun h i => ok h (mark h i)⟩
  · exact fun h g eq => funext fun i => congrArg (clockBin d T m ε) (visible h g eq i)

/-- If the public record includes action through each mark, use the
Lipschitz coordinate for any positive choice of trade parameter. -/
theorem meter_memory (w : ∀ h, History a (endState h)) (d : State)
    (mark : H → I → ℕ) (record : H → R)
    (visible : ∀ h g, record h = record g →
      ∀ i, (w h).stamp (mark h i) = (w g).stamp (mark g i))
    (hm : 0 < m) (he : 0 < ε) (hl : 0 < l) (duration : ∀ h, (w h).elapsed ≤ T)
    (margin : ∀ h, (w h).room d m) :
    ApproxWithBits record (fun h i => (w h).contrast d (mark h i)) ε
      (coordinateBits (timeRate d l * T + 5*l/2 * (-Real.log m)) (1/m) (-Real.log m) ε) := by
  apply approxWithBits_of_coordinate (fun h i => (w h).meter d l (mark h i)) _ he
    (fun h i => (margin h).contrast_le hm _) (fun h i =>
      (margin h).meter_bounds hm (duration h) hl _)
    (fun h i j => (margin h).contrast_meter hm hl _ _)
  intro h g eq
  funext i
  simp only [meter, visible h g eq i]

end
end APulso.History
