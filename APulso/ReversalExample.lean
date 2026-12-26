import APulso.Reversal

/-! A concrete instance using the same parameters as the experiment
in examples/reversal.py. No numerical ODE solution enters the proof. -/

namespace APulso.Feedback
open Set

private theorem margin : 1/27 < Real.exp (-3) := by
  have bound : Real.exp 3 < 27 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le
      (show (3:ℕ) ≠ 0 by decide)).trans_eq (by norm_num)
  rw [Real.exp_neg,← one_div]
  exact one_div_lt_one_div_of_lt (Real.exp_pos _) bound

/-- The two solutions from ±V + W/128 cross strictly before time
one and retain the reversed signs at least through time 9/8. -/
theorem example_reversal : ∃ u v, Reversal 0 1 (9/8) (1/128) u v := by
  apply reversal_of_reserve (d := 1/32) (B := 9/8) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  · refine ⟨by norm_num,by norm_num [branch],by norm_num,by norm_num,?_⟩
    rw [← Real.exp_add]
    exact (lt_trans (by norm_num) margin).trans_le (Real.exp_le_exp.mpr (by norm_num))
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right
    (margin.le.trans (Real.exp_le_exp.mpr (by norm_num))) (by norm_num))
  norm_num

end APulso.Feedback
