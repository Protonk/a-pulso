import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! Sum the responses to nonnegative inputs before squaring. Different
outputs may have different decay rates. The bound costs no factor for
the number of rates, or for the length of the attained interval. -/

namespace APulso.HeatOverlap
open Real Set MeasureTheory
noncomputable section

variable {s b t r q : ℝ} {h g : ℝ → ℝ}

/-- A normalized exponential convolution starting at zero. -/
def response (r s : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  ∫ v in s..t, r * exp (-r * (t-v)) * h v

theorem response_nonneg (hr : 0 < r) (nn : ∀ v ∈ Icc s b, 0 ≤ h v)
    (ht : t ∈ Icc s b) : 0 ≤ response r s h t :=
  intervalIntegral.integral_nonneg ht.1 fun v hv =>
    mul_nonneg (mul_pos hr (exp_pos _)).le (nn v (Icc_subset_Icc_right ht.2 hv))

private theorem factor (r s : ℝ) (h : ℝ → ℝ) :
    response r s h = fun t => exp (-r * t) * ∫ v in s..t, r * exp (r*v) * h v := by
  funext t
  rw [response, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [show -r * (t-v) = -r*t + r*v by ring, Real.exp_add]
  ring

theorem response_cont (sb : s ≤ b) (r : ℝ) (ch : ContinuousOn h (Icc s b)) :
    ContinuousOn (response r s h) (Icc s b) := by
  have c : ContinuousOn (fun v => r * exp (r*v) * h v) (Icc s b) := by fun_prop
  have cp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := s) (b := b) (by rw [uIcc_of_le sb]; exact c.integrableOn_Icc)
  rw [uIcc_of_le sb] at cp
  rw [factor]
  exact ContinuousOn.fun_mul (by fun_prop) cp

theorem response_rate (r : ℝ) (ch : ContinuousOn h (Icc s b)) (ht : t ∈ Ioo s b) :
    HasDerivAt (response r s h) (r * (h t - response r s h t)) t := by
  have c : ContinuousOn (fun v => r * exp (r*v) * h v) (Icc s b) := by fun_prop
  have ci := c.mono Ioo_subset_Icc_self
  have d := intervalIntegral.integral_hasDerivAt_right
    ((c.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (ci.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (ci.continuousAt (isOpen_Ioo.mem_nhds ht))
  rw [factor]
  apply ((((hasDerivAt_id' t).const_mul (-r)).exp).fun_mul d).congr_deriv
  have e : exp (-r*t) * exp (r*t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  linear_combination r * h t * e

/-- The mixed product has a nonnegative terminal term. Each input
is paired once with the other response. -/
theorem pair (sb : s ≤ b) (hr : 0 < r) (hq : 0 < q)
    (ch : ContinuousOn h (Icc s b)) (cg : ContinuousOn g (Icc s b))
    (nh : ∀ t ∈ Icc s b, 0 ≤ h t) (ng : ∀ t ∈ Icc s b, 0 ≤ g t) :
    (∫ t in s..b, response r s h t * response q s g t) ≤
      (∫ t in s..b, response r s h t * g t) + (∫ t in s..b, response q s g t * h t) := by
  let y := response r s h
  let z := response q s g
  have cy := response_cont sb r ch
  have cz := response_cont sb q cg
  have iy := ((cy.fun_mul cg).const_mul q).intervalIntegrable_of_Icc sb (μ := volume)
  have iz := ((cz.fun_mul ch).const_mul r).intervalIntegrable_of_Icc sb (μ := volume)
  have iyz := ((cy.fun_mul cz).const_mul (r+q)).intervalIntegrable_of_Icc sb (μ := volume)
  have law (t) (ht : t ∈ Ioo s b) : HasDerivWithinAt (fun v => y v * z v)
      (q * (y t * g t) + r * (z t * h t) - (r+q) * (y t * z t)) (Ioi t) t := by
    apply ((response_rate r ch ht).fun_mul (response_rate q cg ht)).hasDerivWithinAt.congr_deriv
    unfold y z
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le sb
    (cy.fun_mul cz) law ((iy.add iz).sub iyz)
  erw [intervalIntegral.integral_sub (iy.add iz) iyz, intervalIntegral.integral_add iy iz,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at eq
  have zero (a : ℝ) (f : ℝ → ℝ) : response a s f s = 0 := by simp [response]
  simp only [zero, zero_mul, sub_zero] at eq
  have end_nn := mul_nonneg (response_nonneg hr nh (right_mem_Icc.mpr sb))
    (response_nonneg hq ng (right_mem_Icc.mpr sb))
  have left := intervalIntegral.integral_nonneg (μ := volume) sb
    (fun t ht => mul_nonneg (response_nonneg hr nh ht) (ng t ht))
  have right := intervalIntegral.integral_nonneg (μ := volume) sb
    (fun t ht => mul_nonneg (response_nonneg hq ng ht) (nh t ht))
  apply le_of_mul_le_mul_left _ (add_pos hr hq)
  linarith only [eq,end_nn,mul_nonneg hr.le left,mul_nonneg hq.le right]

variable {ι : Type*} {r : ι → ℝ} {h : ι → ℝ → ℝ}

private theorem expand (sb : s ≤ b) (F : Finset ι) {u v : ι → ℝ → ℝ}
    (cu : ∀ i ∈ F, ContinuousOn (u i) (Icc s b))
    (cv : ∀ i ∈ F, ContinuousOn (v i) (Icc s b)) :
    (∫ t in s..b, (∑ i ∈ F, u i t) * ∑ j ∈ F, v j t) =
      ∑ i ∈ F, ∑ j ∈ F, ∫ t in s..b, u i t * v j t := by
  have c (i) (hi : i ∈ F) (j) (hj : j ∈ F) := (cu i hi).fun_mul (cv j hj)
  simp_rw [Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j ∈ F, u i t * v j t)
    (fun i hi => (continuousOn_finsetSum F (c i hi)).intervalIntegrable_of_Icc sb)]
  exact Finset.sum_congr rfl fun i hi => intervalIntegral.integral_finsetSum
    (fun j hj => (c i hi j hj).intervalIntegrable_of_Icc sb)

/-- One mixed term for each order, summed before any estimate in time. -/
theorem overlap (sb : s ≤ b) (F : Finset ι) (pos : ∀ i ∈ F, 0 < r i)
    (cont : ∀ i ∈ F, ContinuousOn (h i) (Icc s b))
    (nn : ∀ i ∈ F, ∀ t ∈ Icc s b, 0 ≤ h i t) :
    (∫ t in s..b, (∑ i ∈ F, response (r i) s (h i) t) ^ 2) ≤
      2 * ∫ t in s..b, (∑ i ∈ F, response (r i) s (h i) t) * ∑ i ∈ F, h i t := by
  let y i := response (r i) s (h i)
  have cy (i) (hi : i ∈ F) : ContinuousOn (y i) (Icc s b) := response_cont sb _ (cont i hi)
  have step := Finset.sum_le_sum (s := F) fun i hi => Finset.sum_le_sum (s := F) fun j hj =>
    pair sb (pos i hi) (pos j hj) (cont i hi) (cont j hj) (nn i hi) (nn j hj)
  simp only [Finset.sum_add_distrib] at step
  simp_rw [sq]
  rw [expand sb F cy cy, expand sb F cy cont, two_mul]
  exact step.trans_eq (congrArg (_ + ·) Finset.sum_comm)

/-- The square of the sum of the responses costs at most four
times the square of the sum of the inputs, after integration. -/
theorem square (sb : s ≤ b) (F : Finset ι) (pos : ∀ i ∈ F, 0 < r i)
    (cont : ∀ i ∈ F, ContinuousOn (h i) (Icc s b))
    (nn : ∀ i ∈ F, ∀ t ∈ Icc s b, 0 ≤ h i t) :
    (∫ t in s..b, (∑ i ∈ F, response (r i) s (h i) t) ^ 2) ≤
      4 * ∫ t in s..b, (∑ i ∈ F, h i t) ^ 2 := by
  let H t := ∑ i ∈ F, response (r i) s (h i) t
  let G t := ∑ i ∈ F, h i t
  have cH : ContinuousOn H (Icc s b) :=
    continuousOn_finsetSum F fun i hi => response_cont sb _ (cont i hi)
  have cG : ContinuousOn G (Icc s b) := continuousOn_finsetSum F cont
  have iy := (cH.fun_pow 2).intervalIntegrable_of_Icc sb (μ := volume)
  have ig := ((cG.fun_pow 2).const_mul 4).intervalIntegrable_of_Icc sb (μ := volume)
  have le := intervalIntegral.integral_mono_on sb
    (((cH.fun_mul cG).const_mul 4).intervalIntegrable_of_Icc sb) (iy.add ig) (by
      intro t _
      linarith only [sq_nonneg (H t - 2 * G t)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add iy ig,
    intervalIntegral.integral_const_mul] at le
  unfold H G at le
  linarith only [overlap sb F pos cont nn,le]

end
end APulso.HeatOverlap
