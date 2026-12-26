import APulso.ThreadWeights
import Mathlib.Analysis.Real.Pi.Bounds

/-! A lower bound on a weighted observation of the actual amplitude.
Replace exp(t−1) by a tangent. The resulting quartic integrates against
the two sine harmonics of a by a finite antiderivative. -/

namespace APulso.Thread
open Real Set DrivenRows
noncomputable section

private def W (x : ℝ) := 1999/1000 * (74/100 * (13/10 - x)) - u x
private def D₁ (x : ℝ) := -24513/50000 - 3951/500*x + 603/200*x^2 - 752/25*x^3
private def D₂ (x : ℝ) := -3951/500 + 603/100*x - 2256/25*x^2
private def D₃ (x : ℝ) := 603/100 - 4512/25*x
private def D₄ : ℝ := -4512/25

private theorem derivatives (x : ℝ) :
    HasDerivAt W (D₁ x) x ∧ HasDerivAt D₁ (D₂ x) x ∧
    HasDerivAt D₂ (D₃ x) x ∧ HasDerivAt D₃ D₄ x := by
  have h := hasDerivAt_id' x
  have h₂ := h.fun_pow 2
  have h₃ := h.fun_pow 3
  have h₄ := h.fun_pow 4
  refine ⟨?_,?_,?_,?_⟩
  · have d := ((((h.const_mul (989/1000)).const_sub 1).add
      (h₂.const_mul (3951/1000))).sub (h₃.const_mul (1005/1000))).add (h₄.const_mul (752/100))
    convert! (((h.const_sub (13/10)).const_mul (74/100)).const_mul (1999/1000)).sub d using 1
    norm_num [D₁]
    ring
  · convert! (((h.const_mul (3951/500)).const_sub (-24513/50000)).add
      (h₂.const_mul (603/200))).sub (h₃.const_mul (752/25)) using 1
    norm_num [D₂]
    ring
  · convert! ((h.const_mul (603/100)).const_add (-3951/500)).sub
      (h₂.const_mul (2256/25)) using 1
    norm_num [D₃]
    ring
  · convert! (h.const_mul (4512/25)).const_sub (603/100) using 1
    norm_num [D₄]

private def primitive (r t : ℝ) :=
  (W (1-t) - D₂ (1-t)/r^2 + D₄/r^4) * cos (r*t) +
    (D₁ (1-t)/r - D₃ (1-t)/r^3) * sin (r*t)

private theorem primitive_deriv {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (primitive r) (W (1-t) * (-r * sin (r*t))) t := by
  obtain ⟨d₀,d₁,d₂,d₃⟩ := derivatives (1-t)
  have hx := (hasDerivAt_id' t).const_sub 1
  have h := (hasDerivAt_id' t).const_mul r
  have d := ((d₀.comp t hx).sub ((d₂.comp t hx).div_const (r^2))).add_const (D₄/r^4)
  have b := ((d₁.comp t hx).div_const r).sub ((d₃.comp t hx).div_const (r^3))
  convert! (d.mul h.cos).add (b.mul h.sin) using 1
  simp only [Function.comp_apply,Pi.sub_apply]
  field_simp
  ring

private def Q (t : ℝ) :=
  4/5 * primitive (2*π) t - 1/5 * primitive (4*π) t

private theorem harmonics {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    a t = 4/5 * (-(2*π) * sin (2*π*t)) - 1/5 * (-(4*π) * sin (4*π*t)) := by
  rw [a,indicator_of_mem (show t ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.1], ht.2⟩),
    show 4*π*t = 2*(2*(π*t)) by ring,show 2*π*t = 2*(π*t) by ring,
    sin_two_mul (2*(π*t)),sin_two_mul (π*t),cos_two_mul,
    show cos (π*t)^2 = 1-sin (π*t)^2 by linarith only [sin_sq_add_cos_sq (π*t)]]
  ring

private theorem Q_deriv (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) :
    HasDerivAt Q (W (1-t) * a t) t := by
  have d (k : ℝ) (hk : 0 < k) :=
    primitive_deriv (show k*π ≠ 0 by positivity) t
  convert! ((d 2 (by norm_num)).const_mul (4/5)).sub
    ((d 4 (by norm_num)).const_mul (1/5)) using 1
  rw [harmonics ht]
  ring


private theorem exact_value :
    Q 1 - Q (1/2) = -501971/5000000 + 585129/80000 * (π^2)⁻¹ -
      2256/125 * ((π^2)⁻¹)^2 := by
  unfold Q primitive
  rw [mul_one,mul_one,
    show 2*π*(1/2) = π by ring, show 4*π*(1/2) = 2*π by ring,
    cos_pi,sin_pi,cos_two_pi,sin_two_pi,
    show 4*π = 2*(2*π) by ring,cos_two_mul,sin_two_mul,cos_two_pi,sin_two_pi]
  simp only [mul_zero,add_zero,W,u,D₂,D₄]
  field_simp
  ring

private theorem Q_bound : 42/100 ≤ Q 1 - Q (1/2) := by
  have lower : 1/10 ≤ (π^2)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pi_lt_d2,pi_pos])
  have upper : (π^2)⁻¹ ≤ 103/1000 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pi_gt_d2]
  have b := pow_le_pow_left₀ (by positivity) upper 2
  rw [exact_value]
  linarith only [lower,b]

private theorem tangent (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) :
    74/100 * (13/10 - (1-t)) ≤ exp (t-1) := by
  have e : 74/100 ≤ exp (-(3/10)) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (by positivity)]
    have b := exp_bound' (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num)
      (by norm_num : 0 < (4:ℕ))
    apply b.trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [show t-1 = -(3/10) + (t-1+3/10) by ring,exp_add]
  exact mul_le_mul e ((show 13/10 - (1-t) = (t-1+3/10) + 1 by ring).trans_le
    (add_one_le_exp _)) (by linarith [ht.1]) (exp_pos _).le

theorem moment : 42/100 ≤ 1999/1000 * response 1 (1/2) 1 a -
    (∫ t in (1/2:ℝ)..1, u (1-t) * a t) := by
  have c : Continuous (fun t => u (1-t) * a t) := by
    exact Continuous.mul (by unfold u; fun_prop) a_cont
  have d : Continuous (fun t => 1999/1000 * (exp (1 * (t-1)) * a t)) :=
    continuous_const.mul (Continuous.mul (by fun_prop) a_cont)
  have e : Continuous (fun t => W (1-t) * a t) :=
    Continuous.mul (by unfold W u; fun_prop) a_cont
  have ord : (1/2:ℝ) ≤ 1 := by norm_num
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Q)
    (by rw [uIcc_of_le ord]; exact Q_deriv) (e.intervalIntegrable (1/2) 1)
  apply Q_bound.trans
  rw [← q,response,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (d.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on ord (e.intervalIntegrable _ _)
    ((d.sub c).intervalIntegrable _ _) ?_
  intro t ht
  rw [W,one_mul]
  linarith only [mul_le_mul_of_nonneg_right (tangent t ht) (a_nonneg t ht)]

end
end APulso.Thread
