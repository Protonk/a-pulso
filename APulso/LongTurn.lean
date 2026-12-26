import APulso.LateKick

/-! A return with two coasts of any prescribed positive duration.
The initial and reversed amplitudes have opposite signs and equal
magnitude. The second kick is the insertion point for the terminal test. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open HeatRay
noncomputable section
variable {N : ℕ}

-- Relabelling the endpoint preserves the observations along the path.
private def relabel {a b : State} (w : History still a) (e : a = b) :
    History still b := e ▸ w

private theorem relabel_data {a b : State} (w : History still a) (e : a = b) :
    (relabel w e).events = w.events ∧ (relabel w e).elapsed = w.elapsed ∧
    (relabel w e).kickMass = w.kickMass ∧ (relabel w e).impulse = w.impulse ∧
    (relabel w e).action = w.action ∧ (∀ f, (relabel w e).kickSum f = w.kickSum f) ∧
    marks (relabel w e) = marks w := by
  cases e
  simp [relabel]

private def outward (p : Direction N) : History still (single p (-1/16)) :=
  relabel (History.start.kick (single p (-1/16))) (add_still _)

private def inward (p : Direction N) (h : ℝ) (ht : 0 < h) :
    History still (single p (1/16)) :=
  relabel (((outward p).coast h ((single_ray p _).coast ht.le).1).kick
    (single p ((1 + decay N h)/16))) (by
      rw [((single_ray p _).coast ht.le).2.1, add_single]
      congr 1
      ring)

/-- Travel at amplitude −1/16 and then 1/16, with the sign reversed
after the first coast. The final kick restores the field to rest. -/
def longTurn (p : Direction N) (h : ℝ) (ht : 0 < h) : History still still :=
  relabel (((inward p h ht).coast h ((single_ray p _).coast ht.le).1).kick
    (single p (-decay N h/16))) (by
      rw [((single_ray p _).coast ht.le).2.1, add_single]
      convert single_still p using 2
      ring)

theorem longTurn_events (p : Direction N) (h : ℝ) (ht : 0 < h) :
    (longTurn p h ht).events =
      [.kick (single p (-1/16)), .coast h, .kick (single p ((1 + decay N h)/16)),
       .coast h, .kick (single p (-decay N h/16))] := by
  simp [longTurn, inward, outward, relabel_data, History.events]

theorem longTurn_elapsed (p : Direction N) (h : ℝ) (ht : 0 < h) :
    (longTurn p h ht).elapsed = 2*h := by
  simp [longTurn, inward, outward, relabel_data, History.elapsed, two_mul]

theorem longTurn_mass (p : Direction N) (h : ℝ) (ht : 0 < h) :
    (longTurn p h ht).kickMass ≤ 1/4 := by
  have lo : 0 ≤ decay N h := (Real.exp_pos _).le
  have hi : decay N h ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le)
  norm_num [longTurn, inward, outward, relabel_data, History.kickMass, single_size,
    abs_div, abs_of_nonneg lo, abs_of_nonneg (add_nonneg zero_le_one lo)]
  linarith only [hi]

theorem longTurn_impulse (p : Direction N) (h : ℝ) (ht : 0 < h) :
    (longTurn p h ht).impulse = 0 := by
  have add (x y : ℝ) : (single p x).val + (single p y).val = (single p (x+y)).val :=
    congrArg Subtype.val (add_single p x y)
  simp only [longTurn, inward, outward, relabel_data, History.impulse, zero_add, add]
  rw [show -1/16 + (1 + decay N h)/16 + -decay N h/16 = 0 by ring, single_zero]

theorem longTurn_action (p : Direction N) (h : ℝ) (ht : 0 < h) :
    (longTurn p h ht).action = (1 - decay N h ^ 2)/256 := by
  simp only [longTurn, inward, outward, relabel_data, History.action,
    ((single_ray p _).coast ht.le).2.2, sq_abs]
  ring

theorem longTurn_marks (p q : Direction N) (h : ℝ) (ht : 0 < h) :
    marks (longTurn p h ht) = marks (longTurn q h ht) := by
  simp only [longTurn, inward, outward, relabel_data, marks, mark, History.elapsed,
    History.cost, History.kickSum, History.weight, History.action,
    ((single_ray p _).coast ht.le).2.1, ((single_ray q _).coast ht.le).2.1,
    ((single_ray p _).coast ht.le).2.2, ((single_ray q _).coast ht.le).2.2,
    add_still, add_single, single_size, single_mass, single_G]

/-- Every scalar reading agrees after every operation. The net impulse
vanishes, and all continuations agree from the common endpoint. -/
theorem longTurn_record (p q : Direction N) (h : ℝ) (ht : 0 < h) :
    publicRecord (longTurn p h ht) = publicRecord (longTurn q h ht) := by
  have same := ((longTurn p h ht).future_eq_iff (longTurn q h ht)).mpr
    ⟨rfl, (longTurn_action p h ht).trans (longTurn_action q h ht).symm⟩
  rw [publicRecord, publicRecord, longTurn_marks p q, longTurn_impulse, longTurn_impulse, same]

def longReturn {h T : ℝ} (p : Direction N) (ht : 0 < h) (dur : 2*h ≤ T) : Returns T :=
  ⟨longTurn p h ht, (longTurn_elapsed p h ht).trans_le dur, longTurn_mass p h ht,
    longTurn_impulse p h ht, _, _, _, h, ht, longTurn_events p h ht⟩

/-- Insert after the second kick. The prefix is attained, and just one
coast and one prescribed kick remain. -/
theorem longTurn_edited (p : Direction N) (h : ℝ) (ht : 0 < h) (u : State) :
    ∃ w : History still (addKick (single p (1/16)) u),
      (longTurn p h ht).edited u 3 =
        w.events ++ [.coast h, .kick (single p (-decay N h/16))] := by
  refine ⟨(inward p h ht).kick u, ?_⟩
  rw [History.edited, longTurn_events]
  simp [inward, outward, relabel_data, History.events]

end
end APulso.Modes
