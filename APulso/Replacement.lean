import APulso.Delay
import APulso.Unweight

/-! Replace an arbitrary extra kick by a smoothed one at the same mark,
or use the observed endpoint directly if the independent delay is too long.
Only the original history is subject to the window bound. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Real
noncomputable section
variable {a b d : State} {m ξ Δ s : ℝ}

def remaining (w : History a b) (i : ℕ) : ℝ := w.elapsed - (w.stamp i).1

theorem replacement (w : History a b) (i : ℕ) (hm : 0 < m) (hx : 0 < ξ)
    (small : minusOne d.val ≤ 1/3) (pick : Delay d Δ ξ s)
    (win : w.Window Δ (windowLimit ξ)) (r : w.room d m) :
    m * |fresh (w.edited d i) a -
      (if w.remaining i ≤ s then observable (addKick b (PeriodicIVP.flow.value d (w.remaining i)))
       else fresh (w.edited (PeriodicIVP.flow.value d s) i) a)| ≤ 34*ξ := by
  obtain ⟨c,p,q,pe,qe,st,tm,ac⟩ := w.factor i
  have rem : w.remaining i = q.elapsed := by rw [remaining,st,tm]; simp
  have low (t : ℝ) (ht : 0 ≤ t) (le : t ≤ q.elapsed) (short : t ≤ Δ) :
      q.accrued t ≤ windowLimit ξ := by
    have rate := win p.elapsed (p.elapsed+t) p.elapsed_nonneg (le_add_of_nonneg_right ht)
      (by rw [tm]; exact add_le_add_right le _) (by linarith)
    have ini := ac 0 le_rfl
    rw [add_zero,accrued_zero,add_zero] at ini
    rw [ac t ht, ini, add_sub_cancel_left] at rate
    exact rate
  have key (z : State) (tail : List Instruction) :
      payoff (w.edited z i ++ tail) a =
        p.weight * payoff (q.events ++ tail) (addKick c z) := by
    rw [edited,← pe,← qe,List.append_assoc,p.payoff_events,List.cons_append,payoff_kick]
  have floor : m ≤ payoff (w.edited d i) a := r.inserted_floor i
  rw [rem]
  split
  next near =>
    have live := (exactWeight d).live_prefix q.elapsed_nonneg near pick.live
    have act := low _ q.elapsed_nonneg le_rfl (near.trans pick.short)
    rw [accrued_end _ le_rfl] at act
    refine (fresh_state_gap (k := p.weight * (q.weight * exp (-flowAction d q.elapsed)))
      (E := 6*ξ) hm floor
      (mul_nonneg p.weight_pos.le (mul_nonneg q.weight_pos.le (exp_pos _).le)) ?_).trans
        (by linarith)
    intro tail
    rw [key, mul_assoc p.weight, ← mul_sub, abs_mul, abs_of_pos p.weight_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) p.weight_le_one).trans
      (q.mix_window tail hx small live act)
  next far =>
    have le := le_of_not_ge far
    obtain ⟨f,u,l,time,act,eq⟩ := q.split_time pick.pos.le le
    have act' := act.trans_le (low _ pick.pos.le le pick.short)
    have r' : w.room (PeriodicIVP.flow.value d s) m := by
      unfold room at r ⊢
      linarith only [r, small_nonincreasing d (small.trans_lt (by norm_num)) pick.live]
    refine (fresh_gap (k := exp (-flowAction d s)) (E := 17*ξ) hm floor
      (hm.trans_le (r'.inserted_floor i)) (exp_pos _).le ?_).trans (by linarith)
    intro tail
    rw [key,key,eq,eq, mul_left_comm (exp _) p.weight, ← mul_sub,abs_mul,abs_of_pos p.weight_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) p.weight_le_one).trans
      (u.delay_window (l++tail) hx small pick time act')

end
end APulso.History
