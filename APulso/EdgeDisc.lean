import Mathlib.Analysis.Complex.Liouville

/-! Decay of high rows on a smaller complex time disc. Each application
of the row equation costs one level in height. Cauchy's estimate costs
one layer of the radius. -/

namespace APulso.EdgeDisc
open Metric
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- At a given date, bound the terms feeding k by a common bound for
the rows at height at least height(k) − 1. -/
structure Control (W : ι → ℂ → E) (height freq : ι → ℝ) (c : ℂ) (R H C M : ℝ) : Prop where
  radius : 0 < R
  scale : 0 < H
  cost : 0 ≤ C
  mass : 0 ≤ M
  level : ∀ k, height k ≤ H * freq k
  hol : ∀ k, DifferentiableOn ℂ (W k) (closedBall c R)
  bound : ∀ k, ∀ z ∈ closedBall c R, ‖W k z‖ ≤ M
  row : ∀ k, ∀ z ∈ closedBall c R, ∀ B : ℝ, 0 ≤ B →
    (∀ q, height k - 1 ≤ height q → ‖W q z‖ ≤ B) →
    freq k ^ 2 * ‖W k z‖ ≤ ‖deriv (W k) z‖ + C * freq k * B

/-- The constant in the contraction per level, before division by n. -/
def factor (R H C : ℝ) : ℝ := 2 * H ^ 2 / R + C * H

private theorem step {R H C n a B v : ℝ} (hR : 0 < R) (hH : 0 < H)
    (hC : 0 ≤ C) (hn : 0 < n) (hB : 0 ≤ B) (high : n ≤ H * a)
    (eq : a ^ 2 * v ≤ B / (R / (2*n)) + C * a * B) :
    v ≤ B * (factor R H C / n) := by
  have ha := pos_of_mul_pos_right (hn.trans_le high) hH.le
  have inv : 1 / a ≤ H / n := (div_le_div_iff₀ ha hn).mpr (by simpa using high)
  calc
    v ≤ (B / (R / (2*n)) + C * a * B) / a ^ 2 :=
      (le_div_iff₀' (by positivity)).mpr eq
    _ = B / (R / (2*n)) * (1/a)^2 + C * B * (1/a) := by field_simp
    _ ≤ B / (R / (2*n)) * (H/n)^2 + C * B * (H/n) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) inv 2)
        (by positivity)) (mul_le_mul_of_nonneg_left inv (by positivity))
    _ = B * (factor R H C / n) := by unfold factor; field_simp

variable {W : ι → ℂ → E} {height freq : ι → ℝ} {c : ℂ} {R H C M : ℝ}

/-- Obtain the row inequality from a finite system of shifts. The
coefficients and their common bound are needed only at this date. -/
theorem row_of_equation {σ : Type*} (s : Finset σ) (shift : σ → ι) (a : σ → ℂ)
    {k : ι} {z : ℂ}
    (eq : deriv (W k) z + ((freq k ^ 2 : ℝ) : ℂ) • W k z =
      ∑ i ∈ s, a i • W (shift i) z)
    (reach : ∀ i ∈ s, height k - 1 ≤ height (shift i))
    (size : (∑ i ∈ s, ‖a i‖) ≤ C * freq k)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ q, height k - 1 ≤ height q → ‖W q z‖ ≤ B) :
    freq k ^ 2 * ‖W k z‖ ≤ ‖deriv (W k) z‖ + C * freq k * B := by
  have cap : ‖∑ i ∈ s, a i • W (shift i) z‖ ≤ C * freq k * B := by
    refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right size hB))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (bound _ (reach i hi)) (norm_nonneg _)
  have diff := norm_sub_le (∑ i ∈ s, a i • W (shift i) z) (deriv (W k) z)
  rw [← eq, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), add_comm] at diff
  rw [← eq] at cap
  exact diff.trans (add_le_add_right cap _)

/-- After i steps the height threshold has risen by i, and the disc
has lost i strips of width R/(2n). -/
private theorem descent (h : Control W height freq c R H C M)
    {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ∀ k, (n : ℝ) + i ≤ height k → ∀ z : ℂ, dist z c + i * (R / (2*n)) ≤ R →
      ‖W k z‖ ≤ M * (factor R H C / n)^i := by
  have nr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR := h.radius
  let δ := R / (2*n)
  have hd : 0 < δ := by unfold δ; positivity
  induction i with
  | zero =>
    intro k _ z hz
    simp only [Nat.cast_zero, zero_mul, add_zero] at hz
    simpa using h.bound k z (mem_closedBall.mpr hz)
  | succ i ih =>
    intro k high z hz
    rw [Nat.cast_succ] at high hz
    let B := M * (factor R H C / n)^i
    have hB : 0 ≤ B := by
      have := h.mass
      have := h.cost
      have := h.scale
      unfold B factor
      positivity
    have room (w) (hw : w ∈ closedBall z δ) :
        dist w c + i * δ ≤ R := by
      change dist z c + ((i : ℝ) + 1) * δ ≤ R at hz
      linarith only [hz, mem_closedBall.mp hw, dist_triangle w z c]
    have inside : closedBall z δ ⊆ closedBall c R := by
      intro w hw
      exact mem_closedBall.mpr ((le_add_of_nonneg_right (by positivity)).trans (room w hw))
    have dz := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
      ((h.hol k).diffContOnCl_ball inside) (C := B) (fun w hw =>
        ih k (by linarith only [high]) w (room w (sphere_subset_closedBall hw)))
    have reach : ∀ q, height k - 1 ≤ height q → ‖W q z‖ ≤ B :=
      fun q hq => ih q (by linarith only [high,hq]) z (room z (mem_closedBall_self hd.le))
    have row := h.row k z (inside (mem_closedBall_self hd.le)) B hB reach
    rw [pow_succ, ← mul_assoc]
    exact step hR h.scale h.cost nr hB
      ((show (n : ℝ) ≤ height k by linarith only [high, Nat.cast_nonneg (α := ℝ) i]).trans
        (h.level k)) (row.trans (add_le_add_left dz _))

/-- At height at least 2n the n steps leave a disc of half the radius. -/
theorem Control.bound_half (h : Control W height freq c R H C M)
    {n : ℕ} (hn : 0 < n) {k : ι} (high : 2 * (n : ℝ) ≤ height k)
    {z : ℂ} (hz : z ∈ closedBall c (R/2)) :
    ‖W k z‖ ≤ M * (factor R H C / n)^n := by
  have nr : 0 < (n : ℝ) := by exact_mod_cast hn
  apply descent h hn n k (by rwa [← two_mul]) z
  rw [show n * (R / (2*n)) = R / 2 by field_simp]
  linarith only [mem_closedBall.mp hz]

/-- Cauchy's estimate at the centre, with arbitrary order m. For an edge
at height d + 2n one can take m = 2n + 1. -/
theorem Control.taylor_bound [CompleteSpace E] (h : Control W height freq c R H C M)
    {n : ℕ} (hn : 0 < n) {k : ι} (high : 2 * (n : ℝ) ≤ height k) (m : ℕ) :
    ‖iteratedDeriv m (W k) c‖ / (m.factorial : ℝ) ≤
      M * (factor R H C / n)^n * (2/R)^m := by
  have hR := h.radius
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have cap := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (half_pos hR) ((h.hol k).diffContOnCl_ball (closedBall_subset_closedBall (half_le_self hR.le)))
    (fun _ hz => h.bound_half hn high (sphere_subset_closedBall hz))
  refine (div_le_div_of_nonneg_right cap hfac.le).trans_eq ?_
  rw [div_pow R 2, div_pow 2 R]
  field_simp

end
end APulso.EdgeDisc
