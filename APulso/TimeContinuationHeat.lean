import Toromi.MildRestart

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

theorem disc_bound {R : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (R : ℂ) R) :
    0 < z.re ∧ ‖z‖ ^ 2 < 2 * R * z.re := by
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have hr := (norm_nonneg _).trans_lt hz
  have h := pow_lt_pow_left₀ hz (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,←Complex.sq_norm] at h
  have bound : ‖z‖ ^ 2 < 2 * R * z.re := by linarith
  exact ⟨pos_of_mul_pos_right ((sq_nonneg _).trans_lt bound) (by positivity),bound⟩

theorem scaled_mem {R : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (R : ℂ) R)
    {s : ℝ} (hs : s ∈ Ioc 0 1) : s • z ∈ Metric.ball (R : ℂ) R := by
  have hr := (dist_nonneg (x := z) (y := (R:ℂ))).trans_lt (Metric.mem_ball.mp hz)
  rw [Metric.mem_ball,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hr.le
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_ofReal,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,←Complex.sq_norm,norm_smul,
    Real.norm_of_nonneg hs.1.le,Complex.smul_re,smul_eq_mul]
  have b := mul_lt_mul_of_pos_left (disc_bound hz).2 hs.1
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs.1.le hs.2) (sq_nonneg ‖z‖)]

private theorem heat_integral {x : ℝ} (hx : 0 < x) :
    (∫ s : ℝ in 0..1, Real.exp ((-x) * (1-s))) * x = 1 - Real.exp (-x) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s => Real.exp (-x * s)) 1]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hx.ne')]
  simp only [sub_self, sub_zero,mul_zero,mul_one,integral_exp,Real.exp_zero,smul_eq_mul]
  field_simp
  ring

/-- The heat integral on the unit interval absorbs a square root of its rate. -/
theorem heat_integral_le {x : ℝ} (hx : 0 < x) :
    (∫ s : ℝ in 0..1, Real.exp ((-x) * (1-s))) * Real.sqrt x ≤ 1 := by
  let y := ∫ s : ℝ in 0..1, Real.exp ((-x) * (1-s))
  have hy : 0 ≤ y := intervalIntegral.integral_nonneg zero_le_one
    fun s _ => (Real.exp_pos _).le
  have sml : y ≤ 1 := by
    apply le_of_mul_le_mul_right _ hx
    rw [one_mul, show y * x = _ from heat_integral hx]
    linarith [Real.add_one_le_exp (-x)]
  by_cases h : x ≤ 1
  · exact (mul_le_of_le_one_right hy (Real.sqrt_le_one.mpr h)).trans sml
  have big := (Real.sqrt_le_iff.mpr ⟨hx.le,by nlinarith⟩ : Real.sqrt x ≤ x)
  apply (mul_le_mul_of_nonneg_left big hy).trans
  rw [show y * x = _ from heat_integral hx]
  exact sub_le_self _ (Real.exp_pos _).le

/-- The ray integral recovers one derivative on a disc tangent to zero.
The estimate is uniform in the mode and in the argument of the time step. -/
theorem ray_bound {R δ : ℝ} (hd : 0 < δ) (hr : 2 * R ≤ δ ^ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (R : ℂ) R) (k : Lattice)
    {B : ℝ} (hb : 0 ≤ B) {f : ℝ → CVec}
    (hf : ∀ s ∈ Ioo (0:ℝ) 1, ‖f s‖ ≤ length k * B) :
    ‖z • ∫ s : ℝ in 0..1, Complex.exp (-((1-s : ℝ) : ℂ) * z *
      (length k ^ 2 : ℝ)) • f s‖ ≤ δ * B := by
  let x := z.re * length k ^ 2
  let F := fun s : ℝ => Complex.exp (-((1-s : ℝ) : ℂ) * z *
    (length k ^ 2 : ℝ)) • f s
  have hx := (disc_bound hz).1
  have len : 0 ≤ length k := norm_nonneg _
  have bound (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      ‖F s‖ ≤ Real.exp (-x * (1-s)) * (length k * B) := by
    simp only [F,norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
      Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,mul_zero,sub_zero]
    rw [show -(1-s) * z.re * length k ^ 2 = -x * (1-s) by dsimp [x]; ring]
    exact mul_le_mul_of_nonneg_left (hf s hs) (Real.exp_pos _).le
  by_cases hi : IntervalIntegrable F MeasureTheory.volume 0 1
  · rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
      zero_le_one).trans (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi.norm
        (Continuous.intervalIntegrable (by fun_prop) _ _) bound)) (norm_nonneg z)).trans ?_
    rw [intervalIntegral.integral_mul_const]
    by_cases h : length k = 0
    · simp only [h,zero_mul,mul_zero]
      exact mul_nonneg hd.le hb
    have hx' : 0 < x := mul_pos hx (sq_pos_of_ne_zero h)
    have hz' : ‖z‖ ≤ δ * Real.sqrt z.re := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hx.le]
      exact (disc_bound hz).2.le.trans (mul_le_mul_of_nonneg_right hr hx.le)
    have nonneg : 0 ≤ ∫ s : ℝ in 0..1, Real.exp (-x * (1-s)) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
    apply (mul_le_mul_of_nonneg_right hz' (by positivity)).trans
    have eq : Real.sqrt x = Real.sqrt z.re * length k := by
      rw [show x = _ from rfl,Real.sqrt_mul hx.le,Real.sqrt_sq len]
    have b := heat_integral_le hx'
    rw [eq] at b
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b hb) hd.le using 1 <;> ring
  · rw [intervalIntegral.integral_undef hi,smul_zero,norm_zero]
    exact mul_nonneg hd.le hb

end
end APulso.TimeContinuation
