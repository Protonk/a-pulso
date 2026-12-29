import APulso.OddPair

/-! The rows required by repeated cancellation. At the centre the leading
coefficient is a product of two factorials. The smaller powers change
the leading term by a bounded factor independent of the row number. -/

namespace APulso.OddPair
open Real
noncomputable section

/-- Increment of the heat rate plus the degree already accumulated. -/
def leadingFactor (n k : ℕ) : ℝ :=
  ((k:ℝ)+1)*(k+4) + 2*n*(k+2)

/-- Coefficient of r^k in P n (k+1), where r = 4 exp(t). -/
def leading (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => leading n k * leadingFactor n k

theorem leading_pos (n k : ℕ) : 0 < leading n k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih (by unfold leadingFactor; positivity)

theorem leading_zero (k : ℕ) :
    leading 0 k = (k.factorial : ℝ) * ((k+3).factorial : ℝ) / 6 := by
  induction k with
  | zero => norm_num [leading,Nat.factorial]
  | succ k ih =>
    rw [leading, ih, Nat.factorial_succ k, Nat.factorial_succ (k+3)]
    unfold leadingFactor
    push_cast
    ring

private theorem factor_eq (n k : ℕ) :
    leadingFactor n k = k + (rate (n+k+2) - rate n) := by
  unfold leadingFactor rate
  push_cast
  ring

private theorem heat_gap (n k : ℕ) : 0 ≤ rate (n+k+2) - rate n := by
  apply sub_nonneg.mpr
  unfold rate
  gcongr
  omega

private theorem monomial (c : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => c * (4*exp x)^k) (k * (c * (4*exp t)^k)) t := by
  induction k with
  | zero => simpa using hasDerivAt_const t c
  | succ k ih =>
    simp only [pow_succ, ← mul_assoc c]
    apply (ih.mul ((Real.hasDerivAt_exp t).const_mul 4)).congr_deriv
    push_cast
    ring

/-- Removing the highest monomial leaves a sum of nonnegative terms.
The derivative used in the recurrence preserves this property. -/
private theorem remainder (n k : ℕ) :
    PosExp (fun t => P n (k+1) t - leading n k * (4*exp t)^k) := by
  induction k with
  | zero => simpa [leading,P] using PosExp.const 0 le_rfl
  | succ k ih =>
    have h := (P_posExp n k).add (((PosExp.const 4 (by norm_num)).mul .exp).mul
      (ih.diff.1.add ((PosExp.const _ (heat_gap n k)).mul ih)))
    refine Eq.mp (congrArg PosExp ?_) h
    funext t
    have der := (((P_posExp n (k+1)).diff.2 t).fun_sub (monomial (leading n k) k t)).deriv
    rw [P, leading, factor_eq]
    simp only [Pi.add_apply, Pi.mul_apply, der, pow_succ]
    ring

theorem growth_lower (n k : ℕ) (t : ℝ) :
    leading n k * (4*exp t)^k ≤ P n (k+1) t :=
  sub_nonneg.mp ((remainder n k).nonneg t)

end
end APulso.OddPair
