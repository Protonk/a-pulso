import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Iterating the top edge of a finite Fourier support

Set `P = 1`, `Q = X` in each homogeneous polynomial. The degree `N` of the
homogeneous polynomial is supplied separately. The operator on the edge is
`c P Q (∂_Q - ∂_P)`. Even in the presence of a factor `(P+Q)^m`, the
coefficient of order `m` about `X = -1` recovers a factorial.
-/

noncomputable section

namespace APulso.EdgeIteration

open Polynomial Finset

/-- One transport from degree `N` to degree `N + 1`. -/
def step (c : ℝ) (N : ℕ) (f : ℝ[X]) : ℝ[X] :=
  C c * (X * ((1 + X) * derivative f - C (N : ℝ) * f))

/-- The two contributions from `P^(N-i) Q^i` when `i ≤ N`. -/
theorem step_monomial (c : ℝ) (N i : ℕ) :
    step c N (X ^ i) =
      C c * (C (i : ℝ) * X ^ i - C ((N : ℝ) - i) * X ^ (i + 1)) := by
  rw [step, derivative_X_pow, map_sub]
  cases i with
  | zero => simp [mul_comm]
  | succ i =>
    rw [Nat.succ_sub_one]
    ring

/-- The sum `P+Q` is killed by transport. Powers of it pass through intact. -/
theorem step_factor (c : ℝ) (m N : ℕ) (f : ℝ[X]) :
    step c (m + N) ((1 + X) ^ m * f) = (1 + X) ^ m * step c N f := by
  simp only [step, derivative_mul, derivative_pow, map_add, derivative_one,
    derivative_X, zero_add, Nat.cast_add]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one]
    ring

/-- Starting at `PQ` in degree two, apply the transport `j` times. -/
def iter (c : ℝ) : ℕ → ℝ[X]
  | 0 => X
  | j + 1 => step c (j + 2) (iter c j)

theorem iter_eval (c : ℝ) (j : ℕ) :
    (iter c j).eval (-1) = -(c ^ j * ((j + 1).factorial : ℝ)) := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    rw [iter, step]
    simp only [eval_mul, eval_C, eval_X, eval_sub, eval_add, eval_one,
      add_neg_cancel, zero_mul, ih]
    rw [Nat.factorial_succ (j + 1), pow_succ]
    push_cast
    ring

private theorem linear_deg : (1 + X : ℝ[X]).natDegree ≤ 1 := by
  exact (natDegree_add_le _ _).trans (by simp)

theorem iter_degree (c : ℝ) (j : ℕ) : (iter c j).natDegree ≤ j + 2 := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    have der : (derivative (iter c j)).natDegree ≤ j + 1 := by
      refine (natDegree_derivative_le _).trans ?_
      omega
    rw [iter, step]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X, Nat.add_comm 1]
    refine Nat.add_le_add_right ((natDegree_sub_le _ _).trans ?_) 1
    refine max_le (natDegree_mul_le.trans ?_) ((natDegree_C_mul_le _ _).trans ih)
    exact (Nat.add_le_add linear_deg der).trans (by omega)

/-- The surviving factor has exponent `m = d - 2` for an initial degree `d ≥ 2`. -/
def lifted (c : ℝ) (j m : ℕ) : ℝ[X] := (1 + X) ^ m * iter c j

theorem lifted_step (c : ℝ) (j m : ℕ) :
    lifted c (j + 1) m = step c (m + j + 2) (lifted c j m) := by
  rw [lifted, iter, lifted, Nat.add_assoc m, step_factor]

/-- Following only `P^(m+j+1) Q` sees exponential growth at most. -/
theorem lifted_first (c : ℝ) (j m : ℕ) :
    (lifted c j m).coeff 0 = 0 ∧ (lifted c j m).coeff 1 = c ^ j := by
  induction j with
  | zero =>
    rw [lifted, iter, coeff_mul_X _ 0, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
    simp
  | succ j ih =>
    rw [lifted_step, step, add_mul, one_mul]
    simp only [coeff_C_mul, coeff_X_mul_zero, mul_zero, coeff_X_mul _ 0, coeff_sub,
      coeff_add, coeff_derivative, ih.1, ih.2, Nat.cast_zero, zero_add, mul_one,
      add_zero, sub_zero, true_and]
    rw [pow_succ, mul_comm]

theorem lifted_degree (c : ℝ) (j m : ℕ) :
    (lifted c j m).natDegree ≤ m + j + 2 := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow]
  have hm := Nat.mul_le_mul_left m linear_deg
  rw [mul_one] at hm
  exact (Nat.add_le_add hm (iter_degree c j)).trans (by omega)

/-- Read the first possible Taylor coefficient across the line `P + Q = 0`. -/
theorem lifted_coeff (c : ℝ) (j m : ℕ) :
    (taylor (-1) (lifted c j m)).coeff m = -(c ^ j * ((j + 1).factorial : ℝ)) := by
  have root : taylor (-1 : ℝ) (1 + X) = X := by simp
  rw [lifted, taylor_mul, taylor_pow, root]
  simpa only [zero_add, taylor_coeff_zero, iter_eval] using
    coeff_X_pow_mul (taylor (-1) (iter c j)) m 0

/-- An exact alternating sum of the original coefficients. -/
theorem alternating_sum (c : ℝ) (j m : ℕ) :
    (∑ i ∈ range (m + j + 2 + 1),
        (i.choose m : ℝ) * (lifted c j m).coeff i * (-1) ^ (i - m)) =
      -(c ^ j * ((j + 1).factorial : ℝ)) := by
  rw [← lifted_coeff c j m, taylor_coeff, hasseDeriv_apply,
    (lifted c j m).sum_over_range' _ _ (Nat.lt_succ_of_le (lifted_degree c j m)),
    eval_finsetSum]
  · simp only [eval_monomial]
  · simp

/-- The factor `(P+Q)^m` costs at most a binomial coefficient in the lower bound. -/
theorem factorial_bound (c : ℝ) (j m : ℕ) :
    |c| ^ j * ((j + 1).factorial : ℝ) ≤
      ((m + j + 2).choose m : ℝ) *
        ∑ i ∈ range (m + j + 2 + 1), |(lifted c j m).coeff i| := by
  have h := congrArg (fun x : ℝ => |x|) (alternating_sum c j m)
  simp only [abs_neg, abs_mul, abs_pow, Nat.abs_cast] at h
  rw [← h, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.choose_le_choose m (Nat.le_of_lt_succ (mem_range.mp hi))))
    (abs_nonneg _)

/-- A geometric estimate independent of the choice of `m` at each level. -/
theorem two_pow_bound (c : ℝ) (j m : ℕ) :
    |c| ^ j * ((j + 1).factorial : ℝ) ≤
      2 ^ (m + j + 2) * ∑ i ∈ range (m + j + 2 + 1), |(lifted c j m).coeff i| := by
  refine (factorial_bound c j m).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => abs_nonneg _))
  exact_mod_cast Nat.choose_le_two_pow (m + j + 2) m

/-- For fixed `m`, the price of the surviving factor is at most polynomial in the level. -/
theorem power_bound (c : ℝ) (j m : ℕ) :
    |c| ^ j * ((j + 1).factorial : ℝ) * m.factorial ≤
      ((m + j + 2 : ℕ) : ℝ) ^ m *
        ∑ i ∈ range (m + j + 2 + 1), |(lifted c j m).coeff i| := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp
  rw [← div_mul_eq_mul_div]
  exact (factorial_bound c j m).trans
    (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div m (m + j + 2))
      (sum_nonneg fun _ _ => abs_nonneg _))

/-- Restore the absolute amplitudes `a,b` of the two end keys and the common scale
`K`, then normalize each row by the order factorial. -/
theorem restored_bound (c : ℝ) (j m : ℕ) {K a b : ℝ} (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℕ → ℝ)
    (rows : ∀ i ≤ m + j + 2,
      w i = K * |(lifted c j m).coeff i| * a ^ (m + j + 2 - i) * b ^ i) :
    K * |c| ^ j * (min a b / 2) ^ (m + j + 2) ≤
      ∑ i ∈ range (m + j + 2 + 1), w i / ((j + 1).factorial : ℝ) := by
  let N := m + j + 2
  let μ := min a b
  have hμ : 0 ≤ μ := le_min ha hb
  have two : 0 < (2 : ℝ) ^ N := pow_pos (by exact_mod_cast Nat.zero_lt_two) _
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  calc
    _ = K * (μ ^ N / 2 ^ N) * (|c| ^ j * ((j + 1).factorial : ℝ)) := by
      rw [div_pow]
      dsimp [μ, N]
      ring
    _ ≤ K * (μ ^ N / 2 ^ N) *
        (2 ^ N * ∑ i ∈ range (N + 1), |(lifted c j m).coeff i|) :=
      mul_le_mul_of_nonneg_left (two_pow_bound c j m)
        (mul_nonneg hK (div_nonneg (pow_nonneg hμ N) two.le))
    _ = K * μ ^ N * ∑ i ∈ range (N + 1), |(lifted c j m).coeff i| := by
      rw [← mul_assoc, mul_assoc K, div_mul_cancel₀ _ two.ne']
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [rows i hi']
      have key : μ ^ N ≤ a ^ (N - i) * b ^ i := by
        refine le_trans ?_ (mul_le_mul
          (pow_le_pow_left₀ hμ (min_le_left _ _) (N - i))
          (pow_le_pow_left₀ hμ (min_le_right _ _) i)
          (pow_nonneg hμ _) (pow_nonneg ha _))
        rw [← pow_add, Nat.sub_add_cancel hi']
      calc
        _ = K * |(lifted c j m).coeff i| * μ ^ N := by ring
        _ ≤ K * |(lifted c j m).coeff i| * (a ^ (N - i) * b ^ i) :=
          mul_le_mul_of_nonneg_left key (mul_nonneg hK (abs_nonneg _))
        _ = _ := by rw [← mul_assoc]

end APulso.EdgeIteration
