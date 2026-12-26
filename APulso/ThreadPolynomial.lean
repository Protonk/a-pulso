import APulso.ThreadWeights
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A pair of time-dependent weights for the odd and even Fourier rows.
Their differential inequalities are polynomial once we dominate the
speed of transport by its secant. Here x is the time left to switch-off. -/

namespace APulso.Thread
open Real Set
noncomputable section

def du (x : ℝ) := -989/1000 + 7902/1000*x - 3015/1000*x^2 + 3008/100*x^3
def dv (x : ℝ) := 2441/1000 + 708/1000*x + 6555/1000*x^2 + 23340/1000*x^3
def q (x : ℝ) := 244/100 + 312/100*x

theorem u_deriv (x : ℝ) : HasDerivAt u (du x) x := by
  have h := hasDerivAt_id' x
  apply (((((h.const_mul (989/1000)).const_sub 1).add ((h.fun_pow 2).const_mul (3951/1000))).sub
    ((h.fun_pow 3).const_mul (1005/1000))).add ((h.fun_pow 4).const_mul (752/100))).congr_deriv
  norm_num [du]
  ring

theorem v_deriv (x : ℝ) : HasDerivAt v (dv x) x := by
  have h := hasDerivAt_id' x
  apply (((((h.const_mul (2441/1000)).const_add (4/1000)).add ((h.fun_pow 2).const_mul (354/1000))).add
    ((h.fun_pow 3).const_mul (2185/1000))).add ((h.fun_pow 4).const_mul (5835/1000))).congr_deriv
  norm_num [dv]
  ring

theorem u_nn (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : 0 ≤ u x := by
  have a : 0 ≤ 1 - 989/1000*x := by linarith [hx.2]
  have b : 0 ≤ 3951/1000 - 1005/1000*x := by linarith [hx.2]
  rw [show u x = (1 - 989/1000*x) + (3951/1000 - 1005/1000*x)*x^2 + 752/100*x^4 from by
    unfold u; ring]
  positivity

theorem v_nn (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : 0 ≤ v x := by
  have := hx.1
  unfold v
  positivity

theorem q_nn (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : 0 ≤ q x := by
  unfold q
  linarith [hx.1]

-- In x and y = 1-2x the two slacks have positive coefficients.
theorem u_bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : q x * v x ≤ du x + u x := by
  let y := 1-2*x
  have hy : 0 ≤ y := by unfold y; linarith [hx.2]
  have hx' := hx.1
  rw [← sub_nonneg, show du x + u x - q x * v x =
    (124*y^5 + 95688*x*y^4 + 6176*x^2*y^3 + 14376*x^3*y^2 + 1682028*x^4*y + 8400*x^5) / 100000 by
    unfold du u q v y; ring]
  positivity

theorem v_bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : q x * u x ≤ dv x := by
  let y := 1-2*x
  have hy : 0 ≤ y := by unfold y; linarith [hx.2]
  have hx' := hx.1
  rw [← sub_nonneg, show dv x - q x * u x =
    (100*y^5 + 1116*x*y^4 + 4952*x^2*y^3 + 1357436*x^3*y^2 + 3876712*x^4*y + 2400*x^5) / 100000 by
    unfold dv q u y; ring]
  positivity

theorem decay_bounds : 0.6065 ≤ exp (-(1/2)) ∧ exp (-(1/2)) ≤ 0.6066 := by
  have e : exp (-(1/2))^2 = (exp 1)⁻¹ := by
    rw [sq,← exp_add,show -(1/2:ℝ)+ -(1/2) = -1 by norm_num,exp_neg]
  have lo : 0.6065^2 ≤ exp (-(1/2))^2 := by
    rw [e,le_inv_comm₀ (by norm_num) (exp_pos _)]
    exact exp_one_lt_d9.le.trans (by norm_num)
  have hi : exp (-(1/2))^2 ≤ 0.6066^2 := by
    rw [e,inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) exp_one_gt_d9.le
  constructor <;> nlinarith [exp_pos (-(1/2))]

theorem q_bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : 4 * exp (x-1/2) ≤ q x := by
  have a : 0 ≤ 1-2*x := by linarith [hx.2]
  have b : 0 ≤ 2*x := by linarith [hx.1]
  have h := convexOn_exp.2 (mem_univ (-(1/2:ℝ))) (mem_univ (0:ℝ)) a b (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,exp_zero,
    show (1-2*x)* -(1/2:ℝ) + 2*x*0 = x-1/2 by ring] at h
  unfold q
  linarith only [h,mul_le_mul_of_nonneg_left decay_bounds.2 a,a]

end
end APulso.Thread
