import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Positivity.Finset

/-! Summing over pairs of dyadic shells after the heat integration.
The loss depends only on the decay across shell indices. -/

namespace APulso.ShellOverlap
open Finset

variable {r : ℝ}

/-- Count the diagonal once. The shells below it start at distance one. -/
theorem row_bound (hr : 0 ≤ r) (lt : r < 1) (i : ℕ) (J : Finset ℕ) :
    (∑ j ∈ J, r ^ Nat.dist i j) ≤ (1+r) / (1-r) := by
  have geo (S : Finset ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f S) :
      (∑ j ∈ S, r ^ f j) ≤ (1-r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr lt]
    have h := (summable_geometric_of_lt_one hr lt).sum_le_tsum (S.image f)
      (fun _ _ => by positivity)
    rwa [sum_image inj] at h
  rw [← sum_filter_add_sum_filter_not J (fun j => i ≤ j), div_eq_mul_inv, add_mul, one_mul]
  apply add_le_add
  · apply geo
    intro j hj k hk eq
    simp only [mem_coe, mem_filter, Nat.dist] at hj hk eq
    omega
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (geo (J.filter fun j => ¬ i ≤ j) (fun j => i-j-1) ?_) hr)
    · rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have h := (mem_filter.mp hj).2
      rw [← pow_succ', show Nat.dist i j = i-j-1+1 by unfold Nat.dist; omega]
    · intro j hj k hk eq
      simp only [mem_coe, mem_filter] at hj hk
      change i-j-1 = i-k-1 at eq
      omega

theorem column_bound (hr : 0 ≤ r) (lt : r < 1) (j : ℕ) (I : Finset ℕ) :
    (∑ i ∈ I, r ^ Nat.dist i j) ≤ (1+r) / (1-r) := by
  simpa only [Nat.dist_comm] using row_bound hr lt j I

/-- Cauchy with the same weight on each factor. Each shell contributes
its square once, regardless of the two finite cutoffs. -/
theorem overlap (hr : 0 ≤ r) (lt : r < 1) (I J : Finset ℕ) (x y : ℕ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, r ^ Nat.dist i j * x i * y j) ≤
      (1+r) / (1-r) * Real.sqrt (∑ i ∈ I, x i ^ 2) * Real.sqrt (∑ j ∈ J, y j ^ 2) := by
  have pos := sub_pos.mpr lt
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (r := fun i => ∑ j ∈ J, r ^ Nat.dist i j * x i * y j)
    (f := fun i => ∑ j ∈ J, r ^ Nat.dist i j * x i ^ 2)
    (g := fun i => ∑ j ∈ J, r ^ Nat.dist i j * y j ^ 2)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun i _ => sum_sq_le_sum_mul_sum_of_sq_le_mul J
      (fun _ _ => by positivity) (fun _ _ => by positivity)
      (fun j _ => (by ring : _ = _).le))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    sq ((1+r)/(1-r)), mul_assoc (_ * _), mul_mul_mul_comm]
  refine cs.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row_bound hr lt i J) (sq_nonneg _)
  · rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro j _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (column_bound hr lt j I) (sq_nonneg _)

end APulso.ShellOverlap
