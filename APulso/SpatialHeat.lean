import APulso.TimeContinuationHeat

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

/-- The initial heat term pays the spatial weight at cost at most exp(1/4). -/
theorem weighted_initial_bound {x : ℝ} (hx : 0 ≤ x) (k : Lattice) (v : CVec) :
    Real.exp (Real.sqrt x * length k) *
      ‖Complex.exp (-(x:ℂ) * (length k ^ 2 : ℝ)) • v‖ ≤ Real.exp (1/4) * ‖v‖ := by
  simp only [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have sq : (Real.sqrt x * length k)^2 = x * length k^2 := by
    rw [mul_pow,Real.sq_sqrt hx]
  nlinarith [sq_nonneg (Real.sqrt x * length k - 1/2)]

private theorem weighted_kernel_le {x s L : ℝ} (hx : 0 ≤ x) (hs : s ∈ Ioo (0:ℝ) 1)
    (hl : 0 ≤ L) :
    Real.exp (Real.sqrt x * L) * Real.exp (-(1-s) * x * L^2) ≤
      Real.exp (-(x * L^2 / 2) * (1-s)) * Real.exp (1/2) * Real.exp (Real.sqrt (s*x) * L) := by
  have h := mul_nonneg (sub_nonneg.mpr hs.2.le) hx
  have split : Real.sqrt x ≤ Real.sqrt (s*x) + Real.sqrt ((1-s)*x) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt (mul_nonneg hs.1.le hx),Real.sq_sqrt h]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (s*x)) (Real.sqrt_nonneg ((1-s)*x))]
  have sq : (Real.sqrt ((1-s)*x) * L)^2 = (1-s)*x * L^2 := by
    rw [mul_pow,Real.sq_sqrt h]
  simp only [← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right split hl, sq_nonneg (Real.sqrt ((1-s)*x) * L - 1)]

/-- The remaining half of the heat kernel absorbs the derivative from the
quadratic term, uniformly for elapsed times from zero through T. -/
theorem weighted_ray_bound {x T : ℝ} (hx : 0 ≤ x) (hT : x ≤ T) (k : Lattice)
    {B : ℝ} (hb : 0 ≤ B) {f : ℝ → CVec}
    (hf : ∀ s ∈ Ioo (0:ℝ) 1, Real.exp (Real.sqrt (s*x) * length k) * ‖f s‖ ≤ length k * B) :
    Real.exp (Real.sqrt x * length k) *
      ‖(x:ℂ) • ∫ s : ℝ in 0..1, Complex.exp (-((1-s : ℝ) : ℂ) * (x:ℂ) *
        (length k ^ 2 : ℝ)) • f s‖ ≤ Real.sqrt (2 * Real.exp 1 * T) * B := by
  let y := x * length k^2 / 2
  let F := fun s : ℝ => Complex.exp (-((1-s : ℝ) : ℂ) * (x:ℂ) *
    (length k ^ 2 : ℝ)) • f s
  have len : 0 ≤ length k := norm_nonneg _
  have bound (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      Real.exp (Real.sqrt x * length k) * ‖F s‖ ≤
        Real.exp (-y * (1-s)) * (Real.exp (1/2) * (length k * B)) := by
    simp only [F,norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
      Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,mul_zero,sub_zero]
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (weighted_kernel_le hx hs len) (norm_nonneg (f s))).trans
    rw [mul_assoc _ _ ‖f s‖,← mul_assoc _ _ (length k * B)]
    exact mul_le_mul_of_nonneg_left (hf s hs) (by positivity)
  by_cases hi : IntervalIntegrable F MeasureTheory.volume 0 1
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hx,mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm zero_le_one) (Real.exp_pos _).le) hx).trans
    rw [← intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (hi.norm.const_mul _) (Continuous.intervalIntegrable (by fun_prop) _ _) bound) hx).trans
    rw [intervalIntegral.integral_mul_const]
    have hy : 0 ≤ y := by unfold y; positivity
    have cost : (∫ s : ℝ in 0..1, Real.exp (-y * (1-s))) * Real.sqrt y ≤ 1 := by
      rcases hy.eq_or_lt with h|h
      · simp [← h]
      exact heat_integral_le h
    have pay : Real.sqrt (2 * Real.exp 1 * x) * Real.sqrt y = x * Real.exp (1/2) * length k := by
      rw [← Real.sqrt_mul (by positivity),Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      have e : Real.exp (1/2)^2 = Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
      rw [mul_pow,mul_pow,e]
      unfold y
      ring
    calc
      _ = Real.sqrt (2 * Real.exp 1 * x) *
          ((∫ s : ℝ in 0..1, Real.exp (-y * (1-s))) * Real.sqrt y) * B := by
            rw [mul_left_comm _ _ (Real.sqrt y),pay]
            ring
      _ ≤ Real.sqrt (2 * Real.exp 1 * x) * B :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) cost) hb
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left hT (by positivity))) hb
  · rw [intervalIntegral.integral_undef hi,smul_zero,norm_zero,mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hb

end
end APulso.TimeContinuation
