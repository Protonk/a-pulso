import APulso.Disturbance

/-! A common finite continuation after two arcs under the same force.
For the observable estimates smallness is unnecessary. If a reference
discount is already below the error allowance then the full range of
its discounted responses fits inside that allowance. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability
noncomputable section

theorem minusOne_sub_rev (a b : Coeffs) : minusOne (a-b) = minusOne (b-a) := by
  apply tsum_congr
  intro k
  simp only [negativeRow, Pi.sub_apply, norm_sub_rev (a k) (b k)]

namespace Arc
variable {u v : ℝ → State} {f : ℝ → Coeffs} {s t : ℝ}

theorem weight_lower (hu : Arc u f s t) (hv : Arc v f s t) (st : s ≤ t) :
    arcWeight u s t - 3 * minusOne ((v s).val - (u s).val) ≤ arcWeight v s t := by
  have pos : 0 < arcWeight u s t := Real.exp_pos _
  by_cases small : 3 * minusOne ((v s).val - (u s).val) < arcWeight u s t
  · have gap := (le_add_of_nonneg_right (mul_nonneg (mul_pos (by norm_num) pos).le
      (minusOne_nonneg _))).trans (hu.compare hv st small)
    linarith only [(abs_le.mp gap).1]
  · exact (sub_nonpos.mpr (le_of_not_gt small)).trans (Real.exp_pos _).le

/-- Use u as reference for the one-sided loss from its own payoff. -/
private theorem payoff_loss (hu : Arc u f s t) (hv : Arc v f s t) (st : s ≤ t)
    (tail : List Instruction) :
    arcWeight u s t * payoff tail (u t) - arcWeight v s t * payoff tail (v t) ≤
      3 * minusOne ((v s).val - (u s).val) := by
  have pos : 0 ≤ arcWeight u s t := (Real.exp_pos _).le
  by_cases small : 3 * minusOne ((v s).val - (u s).val) < arcWeight u s t
  · have cmp := hu.compare hv st small
    rw [abs_sub_comm] at cmp
    have gap := (terminal_product_bound pos (payoff_nonneg tail (v t)) (payoff_le_one _ _)
      (payoff_lipschitz tail (v t) (u t))).trans cmp
    rw [abs_sub_comm] at gap
    exact (le_abs_self _).trans gap
  · exact (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (payoff_nonneg _ _))).trans
      ((mul_le_of_le_one_right pos (payoff_le_one _ _)).trans (le_of_not_gt small))

/-- The same continuation may succeed on only one arm. The payoff at
failure is zero, and the comparison still holds. -/
theorem payoff_gap (hu : Arc u f s t) (hv : Arc v f s t) (st : s ≤ t)
    (tail : List Instruction) :
    |arcWeight v s t * payoff tail (v t) - arcWeight u s t * payoff tail (u t)| ≤
      3 * minusOne ((v s).val - (u s).val) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, hu.payoff_loss hv st tail⟩
  rw [minusOne_sub_rev]
  exact hv.payoff_loss hu st tail

/-- The reference discount also controls the response gap with both
arcs' past action removed. -/
theorem weighted_payoff_gap (hu : Arc u f s t) (hv : Arc v f s t) (st : s ≤ t)
    (tail : List Instruction) :
    arcWeight u s t * |payoff tail (v t) - payoff tail (u t)| ≤
      3 * minusOne ((v s).val - (u s).val) := by
  have pos : 0 ≤ arcWeight u s t := (Real.exp_pos _).le
  by_cases small : 3 * minusOne ((v s).val - (u s).val) < arcWeight u s t
  · have endGap := mul_le_mul_of_nonneg_left (payoff_lipschitz tail (v t) (u t)) pos
    rw [← mul_assoc, mul_comm (arcWeight u s t) 3] at endGap
    exact endGap.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hu.compare hv st small))
  · apply le_trans _ (le_of_not_gt small)
    apply mul_le_of_le_one_right pos
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (payoff_nonneg _ _)).trans (payoff_le_one _ _),
       (sub_le_self _ (payoff_nonneg _ _)).trans (payoff_le_one _ _)⟩

theorem observable_gap (hu : Arc u f s t) (hv : Arc v f s t) (st : s ≤ t) :
    |arcWeight v s t * observable (v t) - arcWeight u s t * observable (u t)| ≤
      3 * minusOne ((v s).val - (u s).val) := by
  simpa only [payoff] using hu.payoff_gap hv st []

theorem weighted_observable_gap (hu : Arc u f s t) (hv : Arc v f s t) (st : s ≤ t) :
    arcWeight u s t * |observable (v t) - observable (u t)| ≤
      3 * minusOne ((v s).val - (u s).val) := by
  simpa only [payoff] using hu.weighted_payoff_gap hv st []

end Arc
end
end APulso
