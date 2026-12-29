import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! The square root of an integrated square on an attained time interval. -/

namespace APulso.TimeSize
open Set MeasureTheory
noncomputable section

def size (s b : ℝ) (x : ℝ → ℝ) := Real.sqrt (∫ t in s..b, x t ^ 2)

variable {s b : ℝ} {x y : ℝ → ℝ}

private theorem expand (sb : s ≤ b) (cx : ContinuousOn x (Icc s b))
    (cy : ContinuousOn y (Icc s b)) (a : ℝ) :
    (∫ t in s..b, (a * x t + y t) ^ 2) =
      (∫ t in s..b, x t ^ 2) * (a * a) + 2 * (∫ t in s..b, x t * y t) * a +
        (∫ t in s..b, y t ^ 2) := by
  have ix := ((cx.fun_pow 2).const_mul (a^2)).intervalIntegrable_of_Icc sb (μ := volume)
  have ixy := ((cx.fun_mul cy).const_mul (2*a)).intervalIntegrable_of_Icc sb (μ := volume)
  have iy := (cy.fun_pow 2).intervalIntegrable_of_Icc sb (μ := volume)
  have eq (t : ℝ) : (a * x t + y t) ^ 2 = a^2 * x t ^ 2 + (2*a) * (x t * y t) + y t ^ 2 :=
    by ring
  simp_rw [eq]
  erw [intervalIntegral.integral_add (ix.add ixy) iy, intervalIntegral.integral_add ix ixy,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- The integrated square is nonnegative for every linear combination.
The discriminant bound includes the cases where a size is zero. -/
theorem triangle (sb : s ≤ b) (cx : ContinuousOn x (Icc s b))
    (cy : ContinuousOn y (Icc s b)) :
    size s b (fun t => x t + y t) ≤ size s b x + size s b y := by
  let X := ∫ t in s..b, x t ^ 2
  let Y := ∫ t in s..b, y t ^ 2
  let K := ∫ t in s..b, x t * y t
  have hx : 0 ≤ X := intervalIntegral.integral_nonneg sb fun _ _ => sq_nonneg _
  have hy : 0 ≤ Y := intervalIntegral.integral_nonneg sb fun _ _ => sq_nonneg _
  have d : discrim X (2*K) Y ≤ 0 := by
    apply discrim_le_zero
    intro a
    rw [← show _ = X * (a * a) + 2*K*a + Y from expand sb cx cy a]
    exact intervalIntegral.integral_nonneg sb fun _ _ => sq_nonneg _
  have cross : K ≤ Real.sqrt X * Real.sqrt Y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    unfold discrim at d
    linarith only [d]
  have h := expand sb cx cy 1
  simp only [one_mul, mul_one] at h
  change Real.sqrt (∫ t in s..b, (x t + y t) ^ 2) ≤ Real.sqrt X + Real.sqrt Y
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [h, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  unfold X Y K at *
  linarith only [cross]

theorem mono (sb : s ≤ b) (cx : ContinuousOn x (Icc s b))
    (cy : ContinuousOn y (Icc s b)) (nn : ∀ t ∈ Icc s b, 0 ≤ x t)
    (le : ∀ t ∈ Icc s b, x t ≤ y t) : size s b x ≤ size s b y :=
  Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on sb
    ((cx.fun_pow 2).intervalIntegrable_of_Icc sb) ((cy.fun_pow 2).intervalIntegrable_of_Icc sb)
    (fun t ht => pow_le_pow_left₀ (nn t ht) (le t ht) 2))

theorem const (sb : s ≤ b) {c : ℝ} (hc : 0 ≤ c) :
    size s b (fun _ => c) = Real.sqrt (b-s) * c := by
  rw [size,intervalIntegral.integral_const, smul_eq_mul, Real.sqrt_mul (sub_nonneg.mpr sb),
    Real.sqrt_sq hc]

end
end APulso.TimeSize
