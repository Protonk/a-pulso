import APulso.CancellationCost

/-! A uniform bound on the ratio to the highest monomial. Two
successive leading factors pay for each skipped multiplication. -/

namespace APulso.OddPair
open Real
noncomputable section

private theorem diff_P (n k : ℕ) (t : ℝ) :
    deriv (P n (k+2)) t = deriv (P n k) t +
      4*exp t * (deriv (P n (k+1)) t + (rate (n+k+2) - rate n) * P n (k+1) t) +
      4*exp t * (deriv (deriv (P n (k+1))) t +
        (rate (n+k+2) - rate n) * deriv (P n (k+1)) t) := by
  apply HasDerivAt.deriv
  rw [P]
  have h := (P_posExp n (k+1)).diff
  apply (((P_posExp n k).diff.2 t).add (((Real.hasDerivAt_exp t).const_mul 4).mul
    ((h.1.diff.2 t).add ((h.2 t).const_mul (rate (n+k+2) - rate n))))).congr_deriv
  simp only [Pi.add_apply]
  ring

/-- Each monomial of degree i in P n k contributes k−1−i copies
of itself. This combination satisfies the original recurrence
with the additional nonnegative term 2 P n k. -/
private def deficit (n k : ℕ) (t : ℝ) :=
  ((k:ℝ)-1) * P n k t - deriv (P n k) t

private theorem deficit_pos (n k : ℕ) : PosExp (deficit n k) := by
  induction k using Nat.twoStepInduction with
  | zero => unfold deficit; simpa [P] using PosExp.const 0 le_rfl
  | one => unfold deficit; simpa [P] using PosExp.const 0 le_rfl
  | more k h g =>
    have gap : 0 ≤ rate (n+k+2) - rate n := by
      apply sub_nonneg.mpr
      unfold rate
      gcongr
      omega
    have pos := (h.add ((PosExp.const 2 (by norm_num)).mul (P_posExp n k))).add
      (((PosExp.const 4 (by norm_num)).mul .exp).mul
        (g.diff.1.add ((PosExp.const _ gap).mul g)))
    refine Eq.mp (congrArg PosExp ?_) pos
    funext t
    have p := (P_posExp n (k+1)).diff
    have der : deriv (deficit n (k+1)) t =
        ((↑(k+1 : ℕ):ℝ)-1) * deriv (P n (k+1)) t - deriv (deriv (P n (k+1))) t :=
      (((p.2 t).const_mul _).fun_sub (p.1.diff.2 t)).deriv
    simp only [Pi.add_apply, Pi.mul_apply, der]
    unfold deficit
    rw [diff_P, P]
    simp only [Pi.add_apply, Pi.mul_apply]
    push_cast
    ring

theorem derivative_upper (n k : ℕ) (t : ℝ) :
    deriv (P n (k+1)) t ≤ k * P n (k+1) t := by
  simpa [deficit] using (deficit_pos n (k+1)).nonneg t

/-- The majorant for the unused part of the sum of reciprocal pairs. -/
private def tail (k : ℕ) : ℝ :=
  (2*(k:ℝ)+5) / (6*(k+1)*(k+2)*(k+3)*(k+4))

private theorem tail_nonneg (k : ℕ) : 0 ≤ tail k := by
  unfold tail
  positivity

private theorem tail_diff (k : ℕ) :
    tail k - tail (k+1) = (leadingFactor 0 k * leadingFactor 0 (k+1))⁻¹ := by
  unfold tail leadingFactor
  push_cast
  field_simp
  ring

private theorem tail_bound (n k : ℕ) :
    (leadingFactor n k * leadingFactor n (k+1))⁻¹ ≤ tail k - tail (k+1) := by
  have le (i : ℕ) : leadingFactor 0 i ≤ leadingFactor n i := by
    unfold leadingFactor
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have pos (i) : 0 < leadingFactor 0 i := by unfold leadingFactor; positivity
  rw [tail_diff]
  exact (inv_le_inv₀ (by unfold leadingFactor; positivity) (by unfold leadingFactor; positivity)).mpr
    (mul_le_mul (le _) (le _) (pos _).le ((pos _).le.trans (le _)))

private theorem upper_step (n k : ℕ) (t : ℝ) :
    P n (k+2) t ≤ P n k t + 4*exp t * leadingFactor n k * P n (k+1) t := by
  have eq : leadingFactor n k = k + (rate (n+k+2) - rate n) := by
    unfold leadingFactor rate
    push_cast
    ring
  rw [P,eq]
  simp only [Pi.add_apply, Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_left (derivative_upper n k t)
    (show 0 ≤ 4 * exp t by positivity)]

private def allowance (k : ℕ) (t : ℝ) :=
  exp ((5/144 - tail k)/(4*exp t)^2)

private theorem allowance_step (n k : ℕ) (t : ℝ) :
    (1 + (leadingFactor n k * leadingFactor n (k+1) * (4*exp t)^2)⁻¹) *
      allowance k t ≤ allowance (k+1) t := by
  let q := (tail k - tail (k+1)) / (4*exp t)^2
  have fee : (leadingFactor n k * leadingFactor n (k+1) * (4*exp t)^2)⁻¹ ≤ q := by
    rw [mul_inv_rev, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (tail_bound n k) (sq_nonneg _)
  have le := mul_le_mul_of_nonneg_right
    (show 1 + (leadingFactor n k * leadingFactor n (k+1) * (4*exp t)^2)⁻¹ ≤ exp q by
      linarith only [fee,add_one_le_exp q])
    (show 0 ≤ allowance k t from (exp_pos _).le)
  refine le.trans_eq ?_
  unfold allowance q
  rw [← exp_add]
  congr 1
  ring

private theorem upper_pair (n k : ℕ) (t : ℝ) :
    P n (k+1) t ≤ leading n k * (4*exp t)^k * allowance k t ∧
    P n (k+2) t ≤ leading n (k+1) * (4*exp t)^(k+1) * allowance k t := by
  induction k with
  | zero =>
    have base : allowance 0 t = 1 := by norm_num [allowance,tail]
    rw [base]
    constructor
    · simp [P,leading]
    · simpa [P,leading,mul_comm] using upper_step n 0 t
  | succ k ih =>
    let r := 4*exp t
    have hr : 0 < r := by unfold r; positivity
    have p (i) : 0 < leadingFactor n i := by unfold leadingFactor; positivity
    have charge := allowance_step n k t
    have rise : allowance k t ≤ allowance (k+1) t := by
      refine le_trans ?_ charge
      exact le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right
        (inv_nonneg.mpr (mul_nonneg (mul_pos (p _) (p _)).le (sq_nonneg _))))
    constructor
    · exact ih.2.trans (mul_le_mul_of_nonneg_left rise
        (mul_nonneg (leading_pos n _).le (by positivity)))
    calc
      P n (k+1+2) t
          ≤ P n (k+1) t + r * leadingFactor n (k+1) * P n (k+2) t := upper_step n (k+1) t
      _ ≤ leading n k * r^k * allowance k t +
          r * leadingFactor n (k+1) * (leading n (k+1) * r^(k+1) * allowance k t) :=
        add_le_add ih.1 (mul_le_mul_of_nonneg_left ih.2 (mul_pos hr (p _)).le)
      _ = leading n (k+2) * r^(k+2) *
          ((1 + (leadingFactor n k * leadingFactor n (k+1) * r^2)⁻¹) * allowance k t) := by
        have pk := p k
        have pk' := p (k+1)
        simp only [leading,pow_succ r]
        field_simp
        ring
      _ ≤ leading n (k+2) * r^(k+2) * allowance (k+1) t :=
        mul_le_mul_of_nonneg_left charge (mul_nonneg (leading_pos n _).le (by positivity))

/-- Both bounds hold at every real parameter, equivalently at every
positive reciprocal shear r. The relative factor is uniform in n and k. -/
theorem growth (n k : ℕ) (t : ℝ) :
    let r := 4*exp t
    leading n k * r^k ≤ P n (k+1) t ∧
      P n (k+1) t ≤ leading n k * r^k * exp (5/(144*r^2)) := by
  refine ⟨growth_lower n k t,(upper_pair n k t).1.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (leading_pos n _).le (by positivity))
  apply exp_le_exp.mpr
  rw [← div_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (tail_nonneg k)) (sq_nonneg _)

end
end APulso.OddPair
