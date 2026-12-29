import APulso.RelayReuse

/-! A finite incidence estimate for §1.34. Each pair of rows is charged
once for each common column, including the diagonal. -/

namespace APulso.SquareMatrix
open Finset
open scoped Classical

variable {α β : Type*}

private theorem gram (rows : Finset α) (f : α → ℝ) (W : α → α → ℝ)
    (hn : ∀ p q, 0 ≤ W p q) (hs : ∀ p q, W p q = W q p)
    {M : ℝ} (hm : ∀ p ∈ rows, (∑ q ∈ rows, W p q) ≤ M) :
    (∑ p ∈ rows, ∑ q ∈ rows, f p * f q * W p q) ≤ M * ∑ p ∈ rows, f p ^ 2 := by
  have h : (∑ p ∈ rows, ∑ q ∈ rows, f p ^ 2 * W p q) ≤ M * ∑ p ∈ rows, f p ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_sum, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hm p hp) (sq_nonneg _)
  have h' : (∑ p ∈ rows, ∑ q ∈ rows, f q ^ 2 * W p q) ≤ M * ∑ p ∈ rows, f p ^ 2 := by
    rw [sum_comm]
    exact le_trans (sum_le_sum fun p _ => sum_le_sum fun q _ => by rw [hs q p]) h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [two_mul (M * _), mul_sum]
  refine le_trans ?_ (add_le_add h h')
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (f p - f q)]) (hn p q)

/-- Test a zero-one matrix on vectors f and g using a bound on the
row sums of its Gram matrix. No restriction on the signs of f or g. -/
theorem bound [DecidableEq β] (N : α → Finset β) (rows : Finset α)
    (cols : Finset β) (f : α → ℝ) (g : β → ℝ) {M : ℝ}
    (sub : ∀ p ∈ rows, N p ⊆ cols)
    (overlap : ∀ p ∈ rows, (∑ q ∈ rows, ((N p ∩ N q).card : ℝ)) ≤ M) :
    (∑ p ∈ rows, f p * ∑ k ∈ N p, g k)^2 ≤
      M * (∑ p ∈ rows, (f p)^2) * ∑ k ∈ cols, (g k)^2 := by
  let a (p : α) (k : β) := if k ∈ N p then f p else 0
  let b (k : β) := ∑ p ∈ rows, a p k
  have lhs : (∑ p ∈ rows, f p * ∑ k ∈ N p, g k) = ∑ k ∈ cols, b k * g k := by
    simp only [b, sum_mul]
    rw [sum_comm (s := cols)]
    refine sum_congr rfl fun p hp => ?_
    have hf : cols.filter (· ∈ N p) = N p := filter_mem_eq_inter .. |>.trans
      (inter_eq_right.mpr (sub p hp))
    simp only [a, ite_mul, zero_mul, ← sum_filter, hf, mul_sum]
  have pair (p : α) (hp : p ∈ rows) (q : α) :
      (∑ k ∈ cols, a p k * a q k) = f p * f q * ((N p ∩ N q).card : ℝ) := by
    have hf : (cols.filter (· ∈ N q)).filter (· ∈ N p) = N p ∩ N q := by
      ext k
      simp only [mem_filter,mem_inter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨sub p hp h.1,h.2⟩,h.1⟩⟩
    simp only [a, ite_mul, mul_ite, mul_zero, zero_mul,
      ← sum_filter, hf, sum_const, nsmul_eq_mul, mul_comm ((N p ∩ N q).card : ℝ)]
  have hb : (∑ k ∈ cols, b k ^ 2) ≤ M * ∑ p ∈ rows, f p ^ 2 := by
    conv_lhs => simp only [b, sq, sum_mul, mul_sum]
    rw [sum_comm (s := cols)]
    refine le_trans ?_ (gram rows f (fun p q => ((N p ∩ N q).card : ℝ))
      (by intros; positivity) (by intros p q; rw [inter_comm]) overlap)
    refine sum_le_sum fun p hp => ?_
    rw [sum_comm]
    refine sum_le_sum fun q _ => ?_
    rw [← pair p hp q]
    exact sum_le_sum fun k _ => (mul_comm _ _).le
  rw [lhs]
  exact (sum_mul_sq_le_sq_mul_sq cols b g).trans
    (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _))

end APulso.SquareMatrix
