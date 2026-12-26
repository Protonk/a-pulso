import APulso.AtTime
import APulso.Intervals

/-! Splitting a coast preserves the action at every clock and all
continuation tests after a kick inserted at any physical time. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
noncomputable section
variable {a b : State} {x y : ℝ}

private theorem subdivide_accrued (w : History a b) (live : x + y ∈ (flowPrefix b).attained)
    (left : x ∈ (flowPrefix b).attained)
    (right : y ∈ (flowPrefix (PeriodicIVP.flow.value b x)).attained) :
    ((w.coast x left).coast y right).accrued = (w.coast (x+y) live).accrued := by
  funext t
  by_cases first : t ≤ w.elapsed + x
  · have cut : t - w.elapsed ≤ x := by linarith
    have full : t - w.elapsed ≤ x + y := cut.trans (le_add_of_nonneg_right right.1)
    simp only [accrued, elapsed, if_pos first, min_eq_left cut, min_eq_left full]
  have late : ¬ t ≤ w.elapsed := by linarith [left.1]
  let r := min (t - (w.elapsed + x)) y
  have hr : 0 ≤ r := le_min (sub_nonneg.mpr (not_le.mp first).le) right.1
  have inside : x + r ∈ (flowPrefix b).attained :=
    (exactWeight b).live_prefix (add_nonneg left.1 hr)
      (add_le_add le_rfl (min_le_right _ _)) live
  have cut : min (t - w.elapsed) (x+y) = x + r := by
    unfold r
    rw [add_min, show x + (t - (w.elapsed + x)) = t - w.elapsed by ring]
  rw [accrued, elapsed, if_neg first, accrued, if_neg late, cut,
    (split_coast b left.1 hr inside).2.2.2, action, add_assoc]

private theorem join_payoff (pre tail : List Instruction) (a : State)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    payoff (pre ++ .coast x :: .coast y :: tail) a =
      payoff (pre ++ .coast (x+y) :: tail) a :=
  payoff_congr pre _ _ (fun u => (payoff_split_coast tail u hx hy).symm) a

/-- The insertion precedes both pieces, lies in the first piece, or
lies in the second. In each case two adjacent coasts recombine on
the same side of the insertion, even if the edited coast fails. -/
theorem subdivide_coast (w : History a b) {h : ℝ} (live : h ∈ (flowPrefix b).attained)
    (left : x ∈ (flowPrefix b).attained)
    (right : y ∈ (flowPrefix (PeriodicIVP.flow.value b x)).attained)
    (sum : x + y = h) :
    let u := (w.coast x left).coast y right
    let v := w.coast h live
    u.accrued = v.accrued ∧ ∀ t, 0 ≤ t → t ≤ v.elapsed → ∀ d tail,
      payoff (u.editedAt d t ++ tail) a = payoff (v.editedAt d t ++ tail) a := by
  subst h
  refine ⟨subdivide_accrued w live left right, ?_⟩
  intro t _ _ d tail
  by_cases early : t ≤ w.elapsed
  · have first := early.trans (le_add_of_nonneg_right left.1)
    simp only [editedAt, elapsed, if_pos early, if_pos first, List.append_assoc,
      List.singleton_append]
    exact join_payoff _ _ _ left.1 right.1
  by_cases first : t ≤ w.elapsed + x
  · have rest : 0 ≤ x - (t - w.elapsed) := by linarith
    have eq := join_payoff (w.events ++ [.coast (t - w.elapsed), .kick d]) tail a rest right.1
    rw [show x - (t - w.elapsed) + y = x + y - (t - w.elapsed) by ring] at eq
    simpa only [editedAt, elapsed, if_neg early, if_pos first, List.append_assoc,
      List.cons_append, List.nil_append] using eq
  · have past : 0 ≤ t - (w.elapsed + x) := sub_nonneg.mpr (not_le.mp first).le
    have eq := join_payoff w.events (.kick d :: .coast (x+y - (t - w.elapsed)) :: tail)
      a left.1 past
    rw [show x + (t - (w.elapsed + x)) = t - w.elapsed by ring] at eq
    simpa only [editedAt, elapsed, events, if_neg early, if_neg first, List.append_assoc,
      List.cons_append, List.nil_append,
      show y - (t - (w.elapsed + x)) = x+y - (t - w.elapsed) by ring] using eq

end
end APulso.History
