import APulso.ForcedValue
import APulso.TestDistance

/-! A second solution to the exercise after §1.12.7.
Both tests use the reference endpoint b, known before the forced run. -/

namespace APulso.Workshop
open Toromi Toromi.SuccessorProcedure Toromi.GlobalControl Toromi.Sobolev
noncomputable section

def nearness (b v : State) : ℝ := 1 - deficit b v

theorem stable_nearness (b : State) : StableTest (nearness b) := by
  constructor
  · intro v
    obtain ⟨lo,hi⟩ := (stable_deficit b).range v
    exact ⟨sub_nonneg.mpr hi, sub_le_self _ lo⟩
  · intro u v
    unfold nearness
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact (stable_deficit b).lip u v

/-- Against a reference reply of weight p at b, nearness detects arrival.
Together the two tests bound the distance with the reference weight. -/
theorem two_tests {g : ℝ → State} {s t p r : ℝ} {a b : State} (st : s ≤ t)
    (budget : r ≤ p) (far : forcedValue g s t (deficit b) a < r)
    (nearby : p - r < forcedValue g s t (nearness b) a) :
    ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t ∧
      p * (3 * minusOne ((u t).val - b.val)) < r := by
  obtain ⟨u,init,arc,pos⟩ := (forcedValue_test_pos_iff st _).mp
    ((sub_nonneg.mpr budget).trans_lt nearby)
  rw [arc.value st init] at far nearby
  unfold nearness at pos nearby
  have below : deficit b (u t) < 1 := sub_pos.mp pos
  have estimate : p * deficit b (u t) < r := by
    rcases le_total p (arcWeight u s t) with h | h
    · exact (mul_le_mul_of_nonneg_right h ((stable_deficit b).range _).1).trans_lt far
    · linarith only [nearby, mul_le_mul_of_nonneg_right h pos.le]
  have uncapped := lt_of_not_ge fun h =>
    (not_le_of_gt below) (le_min le_rfl h)
  exact ⟨u,init,arc,by simpa only [deficit, min_eq_right uncapped.le] using estimate⟩

end
end APulso.Workshop
