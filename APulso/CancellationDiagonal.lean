import APulso.CancellationCost
import Mathlib.LinearAlgebra.Matrix.Block

/-! At the constant term, the lower rows run by a bidiagonal matrix.
Each step above the silent row multiplies the entire stack of derivatives
on the right by a triangular matrix with diagonal at least one. The initial
stack has determinant of absolute value one, even at the repeated rate. -/

namespace APulso.Agreement.Diagonal
open Matrix OddPair
noncomputable section

/-- The rate after rescaling row `j` by the reciprocal of `(-d)^j`. -/
def μ (j : ℕ) : ℝ := 1 + (j : ℝ) * (j - 1)

theorem μ_eq_rate_sub (j : ℕ) : μ j = rate j - j := by
  unfold μ rate
  ring

/-- The rate difference plus the contribution of `h^(-(k+1))`. -/
theorem leadingFactor_eq (n k : ℕ) :
    leadingFactor n k = μ (n+k+2) - μ n + 2 * (k+1) := by
  unfold leadingFactor μ
  push_cast
  ring

/-- At `h = 0` the rows below silent row `n+1` have indices `0,...,n`. -/
def B (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => if i = j then -μ i.val else if i.val = j.val + 1 then 1 else 0

def factor (n k : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  1 + (leadingFactor n k)⁻¹ • (μ n • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) + B n)

/-- Normalized row at `h = 0`, starting one place above the silent row. -/
def G (n : ℕ) : ℕ → Fin (n+1) → ℝ
  | 0 => Pi.single (Fin.last n) 1
  | k+1 => G n k ᵥ* factor n k

theorem G_succ (n k : ℕ) :
    G n (k+1) = G n k + (leadingFactor n k)⁻¹ • (μ n • G n k + G n k ᵥ* B n) := by
  rw [G, factor, vecMul_add, vecMul_one, vecMul_smul, vecMul_add, vecMul_smul, vecMul_one]

/-- Successive derivatives at the constant term. -/
def stack {n : ℕ} (v : Fin (n+1) → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i => v ᵥ* (B n)^i.val

private theorem commutes (n k : ℕ) : Commute (factor n k) (B n) := by
  have h := (Commute.one_right (B n)).smul_right (μ n)
  exact ((Commute.one_right (B n)).add_right
    ((h.add_right (Commute.refl _)).smul_right (leadingFactor n k)⁻¹)).symm

theorem stack_succ (n k : ℕ) : stack (G n (k+1)) = stack (G n k) * factor n k := by
  ext i j
  rw [mul_apply_eq_vecMul, G]
  change ((G n k ᵥ* factor n k) ᵥ* (B n)^i.val) j =
    ((G n k ᵥ* (B n)^i.val) ᵥ* factor n k) j
  rw [vecMul_vecMul, ((commutes n k).pow_right i.val).eq, vecMul_vecMul]

private theorem factor_lower (n k : ℕ) : (factor n k).IsLowerTriangular := by
  intro i j h
  change i < j at h
  have hij : i.val < j.val := h
  simp [factor, one_apply, h.ne, B, show i.val ≠ j.val + 1 by omega]

theorem factor_det (n k : ℕ) :
    (factor n k).det = ∏ i : Fin (n+1), (1 + (leadingFactor n k)⁻¹ * (μ n - μ i.val)) := by
  rw [det_of_isLowerTriangular _ (factor_lower n k)]
  simp [factor, B, sub_eq_add_neg, mul_add]

theorem one_le_factor_det (n k : ℕ) : 1 ≤ (factor n k).det := by
  have hμ : Monotone μ := by
    apply monotone_nat_of_le_succ
    intro i
    unfold μ
    push_cast
    nlinarith
  rw [factor_det]
  refine Finset.one_le_prod fun i _ => le_add_of_nonneg_right (mul_nonneg ?_ ?_)
  · unfold leadingFactor
    positivity
  · exact sub_nonneg.mpr (hμ (Nat.le_of_lt_succ i.isLt))

/-- From the last row, moving down one index at every step is the unique
way to reach column `n-a` in `a` steps. Smaller columns are out of reach. -/
private theorem pow_entry {n : ℕ} (a : ℕ) (j : Fin (n+1)) (hle : j.val + a ≤ n) :
    ((B n)^a) (Fin.last n) j = if j.val + a = n then 1 else 0 := by
  induction a generalizing j with
  | zero => simp [one_apply, Fin.ext_iff, eq_comm]
  | succ a ih =>
    let l : Fin (n+1) := ⟨j.val + 1, by omega⟩
    have hl : l.val = j.val + 1 := rfl
    rw [pow_succ, mul_apply, Finset.sum_eq_single l]
    · rw [ih l (by omega)]
      have hne : l ≠ j := by omega
      simp [B, hne, hl, show j.val + 1 + a = j.val + (a + 1) by omega]
    · intro i _ hil
      by_cases hij : i = j
      · subst i
        rw [ih j (by omega), if_neg (by omega), zero_mul]
      · have hne : i.val ≠ j.val + 1 := fun h => hil (Fin.ext h)
        simp [B, hij, hne]
    · simp

private theorem stack_zero_apply {n : ℕ} (i j : Fin (n+1)) :
    stack (G n 0) i j = ((B n)^i.val) (Fin.last n) j := by
  simp [stack, G]

theorem det_zero (n : ℕ) : |(stack (G n 0)).det| = 1 := by
  let M := (stack (G n 0)).submatrix (Equiv.refl _) Fin.revPerm
  have tri : M.IsLowerTriangular := by
    intro i j h
    change i.val < j.val at h
    change stack (G n 0) i j.rev = 0
    rw [stack_zero_apply, pow_entry _ _ (by rw [Fin.val_rev]; omega),
      if_neg (by rw [Fin.val_rev]; omega)]
  have diag : ∀ i, M i i = 1 := by
    intro i
    change stack (G n 0) i i.rev = 1
    rw [stack_zero_apply, pow_entry _ _ (by rw [Fin.val_rev]; omega),
      if_pos (by rw [Fin.val_rev]; omega)]
  rw [← abs_det_submatrix_equiv_equiv (Equiv.refl _) Fin.revPerm (stack (G n 0)),
    det_of_isLowerTriangular M tri]
  simp [diag]

theorem det_formula (n k : ℕ) :
    |(stack (G n k)).det| =
      ∏ l ∈ Finset.range k, ∏ i : Fin (n+1), (1 + (leadingFactor n l)⁻¹ * (μ n - μ i.val)) := by
  induction k with
  | zero => simp [det_zero]
  | succ k ih =>
    rw [stack_succ, det_mul, abs_mul, ih, Finset.prod_range_succ,
      abs_of_nonneg (zero_le_one.trans (one_le_factor_det n k)), factor_det]

theorem det_lower (n k : ℕ) : 1 ≤ |(stack (G n k)).det| := by
  rw [det_formula]
  refine Finset.one_le_prod fun l _ => ?_
  rw [← factor_det]
  exact one_le_factor_det n l

end
end APulso.Agreement.Diagonal
