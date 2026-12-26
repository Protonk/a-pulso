import APulso.HalfLife

/-! A return from rest with a hidden direction. We record scalar observations
after every operation, including the coast endpoints just before each kick. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section
variable {a b c : State} {N : ℕ}

/-- Physical time and measurements immediately after an operation.
A coast has `kick = none`. A zero kick has `kick = some 0`. -/
structure Mark where
  time : ℝ
  kick : Option ℝ
  size : ℝ
  mass : ℝ
  switchOff : ℝ
  action : ℝ
  cost : ℝ

def mark (w : History a b) (kick : Option ℝ) : Mark :=
  ⟨w.elapsed, kick, minusOne b.val, wiener b.val, observable b, w.action, w.cost⟩

def marks : {b : State} → History a b → List Mark
  | _, .start => []
  | _, .coast w t h => marks w ++ [mark (w.coast t h) none]
  | _, .kick w d => marks w ++ [mark (w.kick d) (some (minusOne d.val))]

/-- The entire scalar trace, the signed net impulse, and every continuation
answer, including failures. -/
def publicRecord (w : History a b) := (marks w, w.impulse, w.future)

-- Rewriting an endpoint preserves the actual instructions and measurements.
private def finish (w : History a b) (e : b = c) : History a c := e ▸ w

private theorem finish_events (w : History a b) (e : b = c) :
    (finish w e).events = w.events := by cases e; rfl

private theorem finish_elapsed (w : History a b) (e : b = c) :
    (finish w e).elapsed = w.elapsed := by cases e; rfl

private theorem finish_mass (w : History a b) (e : b = c) :
    (finish w e).kickMass = w.kickMass := by cases e; rfl

private theorem finish_impulse (w : History a b) (e : b = c) :
    (finish w e).impulse = w.impulse := by cases e; rfl

private theorem finish_action (w : History a b) (e : b = c) :
    (finish w e).action = w.action := by cases e; rfl

private theorem finish_sum (w : History a b) (e : b = c) (f : State → State → ℝ) :
    (finish w e).kickSum f = w.kickSum f := by cases e; rfl

private theorem finish_marks (w : History a b) (e : b = c) :
    marks (finish w e) = marks w := by cases e; rfl

private def depart (p : Direction N) : History still (single p (1/12)) :=
  finish (History.start.kick (single p (1/12))) (add_still _)

private def reverseAtHalf (p : Direction N) : History still (single p (-1/12)) :=
  finish (((depart p).coast _ (single_half p _).1).kick (single p (-1/8))) (by
    rw [(single_half p _).2.1, add_single]
    norm_num)

/-- The first half-life starts at amplitude 1/12, the second at −1/12.
The last kick cancels the surviving amplitude. -/
def turn (p : Direction N) : History still still :=
  finish (((reverseAtHalf p).coast _ (single_half p _).1).kick (single p (1/24))) (by
    rw [(single_half p _).2.1, add_single]
    norm_num
    exact single_still p)

theorem turn_events (p : Direction N) :
    (turn p).events = [.kick (single p (1/12)), .coast (halfLife N),
      .kick (single p (-1/8)), .coast (halfLife N), .kick (single p (1/24))] := by
  simp [turn, reverseAtHalf, depart, finish_events, History.events]

theorem turn_mass (p : Direction N) : (turn p).kickMass = 1/4 := by
  norm_num [turn, reverseAtHalf, depart, finish_mass, History.kickMass, single_size]

theorem turn_elapsed (p : Direction N) : (turn p).elapsed = 2 * halfLife N := by
  simp [turn, reverseAtHalf, depart, finish_elapsed, History.elapsed, two_mul]

theorem turn_action (p : Direction N) : (turn p).action = 1/192 := by
  norm_num [turn, reverseAtHalf, depart, finish_action, History.action, (single_half p _).2.2]

theorem turn_impulse (p : Direction N) : (turn p).impulse = 0 := by
  have add (x y : ℝ) : (single p x).val + (single p y).val = (single p (x+y)).val :=
    congrArg Subtype.val (add_single p x y)
  norm_num [turn, reverseAtHalf, depart, finish_impulse, History.impulse, add, single_zero]

theorem turn_marks (p q : Direction N) : marks (turn p) = marks (turn q) := by
  simp only [turn, reverseAtHalf, depart, finish_marks, marks, mark,
    History.elapsed, finish_elapsed, History.cost, History.kickSum, finish_sum,
    History.weight, History.action, finish_action, (single_half p _).2.1, (single_half q _).2.1,
    (single_half p _).2.2, (single_half q _).2.2, add_still, add_single,
    single_size, single_mass, single_G]

theorem turn_record (p q : Direction N) : publicRecord (turn p) = publicRecord (turn q) := by
  have same := ((turn p).future_eq_iff (turn q)).mpr
    ⟨rfl, (turn_action p).trans (turn_action q).symm⟩
  rw [publicRecord, publicRecord, turn_marks p q, turn_impulse, turn_impulse, same]

end
end APulso.Modes
