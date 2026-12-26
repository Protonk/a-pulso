import APulso.SecondRate
import APulso.Peg

/-! A sign reversal requires a drop in the rescaled energy. Sum
those drops to count reversals visible at a given precision. -/

namespace APulso.SlowMode
open Toromi.Lifetime Toromi.SuccessorProcedure Real
noncomputable section

variable {x : State} {s t B η : ℝ} {n : ℕ}

/-- Keep both endpoints of a sign reversal. The right endpoint
carries a discount for the elapsed time. -/
theorem turn_cost (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    (hs : 0 ≤ s) (st : s ≤ t) (turn : q.signal x s * q.signal x t ≤ 0) :
    (exp (2*s) * q.signal x s)^2 + (exp (s+t) * q.signal x t)^2 ≤
      2 * scaledEnergy x s * (scaledEnergy x s - scaledEnergy x t) := by
  refine le_trans ?_ (q.center_variation live hs st)
  have h := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ exp s ^ 3 * exp t by positivity) turn
  rw [two_mul,exp_add,exp_add,center,center]
  linarith only [h]

/-- Charge each left endpoint just once, even if the dates are
arbitrarily close. The estimate is independent of a leading term. -/
theorem turn_sum (q : SlowMode) (live : Global x)
    (d : ℕ → ℝ) (mono : Monotone d) (start : 0 ≤ d 0)
    (turns : ∀ i < n, q.signal x (d i) * q.signal x (d (i+1)) ≤ 0) :
    ∑ i ∈ Finset.range n, (exp (2*d i) * q.signal x (d i))^2 ≤
      2 * scaledEnergy x (d 0) * (scaledEnergy x (d 0) - scaledEnergy x (d n)) := by
  have pos (i : ℕ) : 0 ≤ d i := start.trans (mono (Nat.zero_le i))
  let A i := scaledEnergy x (d i)
  have anti : Antitone A := fun _ j h => energy_decay (live _ (pos j)) (pos _) (mono h)
  calc
    _ ≤ ∑ i ∈ Finset.range n, 2 * A 0 * (A i - A (i+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have st := Nat.le_succ i
      have e := q.turn_cost (live _ (pos _)) (pos i) (mono st) (turns i (Finset.mem_range.mp hi))
      refine (le_trans (le_add_of_nonneg_right (sq_nonneg _)) e).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (anti (Nat.zero_le _)) (by norm_num))
        (sub_nonneg.mpr (anti st))
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_range_sub']

/-- With a budget and a positive starting date there is a uniform
bound on the number of reversals whose departing reading is at least
η times the second heat scale. -/
theorem turn_count (q : SlowMode) (floor : exp (-B) ≤ observable x)
    (d : ℕ → ℝ) (mono : Monotone d) (start : 0 < d 0)
    (turns : ∀ i < n, q.signal x (d i) * q.signal x (d (i+1)) ≤ 0)
    (nn : 0 ≤ η) (seen : ∀ i < n, η ≤ exp (2*d i) * |q.signal x (d i)|) :
    n * η^2 ≤ 2 * (exp (2*d 0) * peg B (d 0))^2 := by
  have h := q.turn_sum (global_of_floor floor) d mono start.le turns
  have pos (s : ℝ) : 0 ≤ scaledEnergy x s := mul_nonneg (exp_pos _).le (energy_nn _)
  have bound : scaledEnergy x (d 0) ≤ exp (2*d 0) * peg B (d 0) :=
    mul_le_mul_of_nonneg_left (peg_of_floor floor start) (exp_pos _).le
  refine le_trans ?_ (h.trans ?_)
  · rw [← nsmul_eq_mul,← Finset.card_range n,← Finset.sum_const,Finset.card_range]
    apply Finset.sum_le_sum
    intro i hi
    rw [← sq_abs (exp _ * _),abs_mul,abs_of_pos (exp_pos _)]
    exact pow_le_pow_left₀ nn (seen i (Finset.mem_range.mp hi)) _
  rw [mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul bound ((sub_le_self _ (pos _)).trans bound)
      (sub_nonneg.mpr (energy_decay (global_of_floor floor _
        (start.le.trans (mono (Nat.zero_le n)))) start.le (mono (Nat.zero_le n))))
      ((pos _).trans bound)) (by norm_num)

end
end APulso.SlowMode
