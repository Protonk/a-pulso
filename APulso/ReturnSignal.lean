import APulso.Signal

/-! The vertical row at the original wavevector records the time integral
of the two directly driven rows. Its leading term is quadratic in the kick. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set MeasureTheory DrivenRows
noncomputable section

theorem DrivenRows.response_deriv (r s : ℝ) {b : ℝ → ℝ} (cb : Continuous b) (t : ℝ) :
    HasDerivAt (fun x => response r s x b) (-r * response r s t b + b t) t := by
  let f x := Real.exp (r*x) * b x
  have cf : Continuous f := by unfold f; fun_prop
  have di := intervalIntegral.integral_hasDerivAt_right
      (cf.intervalIntegrable s t) cf.stronglyMeasurable.stronglyMeasurableAtFilter
      cf.continuousAt
  have eq (t : ℝ) : response r s t b = Real.exp (-r*t) * ∫ x in s..t, f x := by
    rw [response, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [f]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  simp only [eq]
  have dp : HasDerivAt (fun x => Real.exp (-r*x)) (Real.exp (-r*t) * -r) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-r)).exp
  apply (dp.mul di).congr_deriv
  dsimp [f]
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero]
  ring

theorem DrivenRows.response_continuous (r s : ℝ) {b : ℝ → ℝ} (cb : Continuous b) :
    Continuous fun t => response r s t b :=
  continuous_iff_continuousAt.mpr fun t => (response_deriv r s cb t).continuousAt

namespace Nine

variable {u : ℝ → State} {a g : ℝ → ℝ} {s H ε : ℝ}

theorem test_cont {f : ℝ → Coeffs} (hu : Arc u f s H) :
    ContinuousOn (fun t => test (u t)) (Icc s H) :=
  ((Complex.continuous_im.comp_continuousOn (row_cont hu 1)).add
    (Complex.continuous_im.comp_continuousOn (row_cont hu (-1)))).neg.div_const 2

theorem change_cont (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H) (ε : ℝ) (m : ℤ) :
    ContinuousOn (change u a ε m) (Icc s H) :=
  ((row_cont hu m).sub (row_cont base m)).div_const _

/-- The signed input into the real part of a row from its two neighbors. -/
def neighborSum (u : ℝ → State) (a : ℝ → ℝ) (ε : ℝ) (m : ℤ) (t : ℝ) :=
  -(change u a ε (m-1) t).im - (change u a ε (m+1) t).im

theorem neighbors_cont (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H) (ε : ℝ) (m : ℤ) :
    ContinuousOn (neighborSum u a ε m) (Icc s H) :=
  (Complex.continuous_im.comp_continuousOn (change_cont base hu ε (m-1))).neg.sub
    (Complex.continuous_im.comp_continuousOn (change_cont base hu ε (m+1)))

private theorem feed_real (u : ℝ → State) (a : ℝ → ℝ) (ε s t : ℝ) (m : ℤ) :
    (feed (change u a ε) ε s m t).re =
      -(speed ε s t / 2) * neighborSum u a ε m t := by
  simp [feed, neighborSum]
  ring

private theorem return_law (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (m : ℤ) (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (fun x => (change u a ε m x).re)
      (-(1+(m:ℝ)^2) * (change u a ε m t).re +
        -(speed ε s t / 2) * neighborSum u a ε m t) (Ici t) t := by
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (change_law base hu jump ne m t ht)
  have len : length (key m)^2 = 1 + (m:ℝ)^2 := by
    simp [key,length,vector,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  have dr : (direction m).re = 0 := by unfold direction; split <;> simp
  simpa only [len, Complex.reCLM_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, dr, mul_zero, add_zero,
    feed_real, Function.comp_def] using d

/-- In each row, the two imaginary neighbors drive the real part. The
horizontal decay exactly cancels one unit of the receiving heat rate. -/
theorem neighbor_identity (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s ≤ H) (m : ℤ) :
    -2 * (row (u H) m - row (ux a H) m).re / ε^2 =
      Real.exp (-(H-s)) * ∫ x in s..H, Real.exp ((m:ℝ)^2 * (x-H)) * neighborSum u a ε m x := by
  let p x := Real.exp ((1 + (m:ℝ)^2) * (x-H))
  have cp : Continuous p := by unfold p; fun_prop
  have dp (x : ℝ) : HasDerivAt p (p x * (1 + (m:ℝ)^2)) x := by
    simpa [p] using ((((hasDerivAt_id' x).sub_const H).const_mul (1 + (m:ℝ)^2)).exp)
  have dz (x : ℝ) (hx : x ∈ Ioo s H) :
      HasDerivWithinAt (fun t => p t * (change u a ε m t).re)
        (-(ε/2) * Real.exp (-(H-s)) *
          (Real.exp ((m:ℝ)^2 * (x-H)) * neighborSum u a ε m x)) (Ioi x) x := by
    have d := (dp x).hasDerivWithinAt.mul
      ((return_law base hu jump ne m x ⟨hx.1.le,hx.2⟩).mono Ioi_subset_Ici_self)
    have eq : Real.exp (-(H-s)) * Real.exp ((m:ℝ)^2 * (x-H)) = p x * Real.exp (-(x-s)) := by
      unfold p
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    convert! d using 1
    rw [← mul_assoc, mul_assoc (-(ε/2)) (Real.exp _), eq, speed]
    ring
  have cz := Complex.continuous_re.comp_continuousOn (change_cont base hu ε m)
  have cf : ContinuousOn (fun t => Real.exp ((m:ℝ)^2 * (t-H)) * neighborSum u a ε m t)
      (Icc s H) := ContinuousOn.mul (by fun_prop) (neighbors_cont base hu ε m)
  have sol := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le st
    (cp.continuousOn.mul cz) dz ((cf.const_mul _).intervalIntegrable_of_Icc st)
  have init := (change_system base hu jump ne).init m
  change (∫ x in s..H, -(ε/2) * Real.exp (-(H-s)) *
    (Real.exp ((m:ℝ)^2 * (x-H)) * neighborSum u a ε m x)) =
      p H * (change u a ε m H).re - p s * (change u a ε m s).re at sol
  simp only [intervalIntegral.integral_const_mul, init, Complex.zero_re,
    mul_zero, sub_zero, show p H = 1 by simp [p], one_mul] at sol
  rw [change, Complex.div_ofReal_re] at sol
  rw [show -2 * (row (u H) m - row (ux a H) m).re / ε^2 =
    (-2 / ε) * ((row (u H) m - row (ux a H) m).re / ε) by ring, ← sol]
  field_simp

/-- The original wavevector stores the signed integral of the actual
sine test over the whole replay. This identity has no smallness condition. -/
theorem return_identity (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0) (st : s ≤ H) :
    -(row (u H) 0 - row (ux a H) 0).re / ε^2 =
      Real.exp (-(H-s)) * ∫ t in s..H, test (u t) / ε := by
  have eq (x : ℝ) : neighborSum u a ε 0 x = 2 * (test (u x) / ε) := by
    simp [neighborSum, change, x_row, test, Complex.div_ofReal_im]
    ring
  have h := neighbor_identity base hu jump ne st 0
  simp only [Int.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, Real.exp_zero, one_mul,
    eq, intervalIntegral.integral_const_mul] at h
  linear_combination h / 2

theorem feedbackCost_mono (ca : Continuous a) (small : |ε| * (H-s) < 1)
    {t : ℝ} (ht : t ∈ Icc s H) : feedbackCost a ε s t ≤ feedbackCost a ε s H := by
  have cb : Continuous (input a s) := by unfold input; fun_prop
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) (abs_nonneg ε)
  have pos (x : ℝ) (hx : s ≤ x) : 0 ≤ ∫ t in s..x, |input a s t| :=
    intervalIntegral.integral_nonneg hx (fun _ _ => abs_nonneg _)
  have st := ht.1.trans ht.2
  unfold feedbackCost
  apply mul_le_mul h _
    (div_nonneg (pos t ht.1) (sub_nonneg.mpr (h.trans small.le)))
    (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr st))
  apply div_le_div₀ (pos H st) _ (sub_pos.mpr small) (sub_le_sub_left h 1)
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) (cb.abs.intervalIntegrable _ _)

/-- Even if the terminal direct response vanishes, its integral can
give a strictly signed real excess at the original wavevector. -/
theorem return_accuracy (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) (ca : Continuous a) :
    |-(row (u H) 0 - row (ux a H) 0).re / ε^2 -
      Real.exp (-(H-s)) * (∫ t in s..H, response 2 s t (input a s))| ≤
      Real.exp (-(H-s)) * (H-s) * feedbackCost a ε s H := by
  have cb : Continuous (input a s) := by unfold input; fun_prop
  rw [return_identity base hu jump ne st, ← mul_sub, abs_mul,
    abs_of_pos (Real.exp_pos _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← intervalIntegral.integral_sub (((test_cont hu).div_const ε).intervalIntegrable_of_Icc st)
    ((response_continuous 2 s cb).intervalIntegrable _ _), ← Real.norm_eq_abs,
    mul_comm, ← abs_of_nonneg (sub_nonneg.mpr st)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le st]
  intro t ht
  have hx : t ∈ Icc s H := ⟨ht.1.le,ht.2⟩
  have sub := (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 s) (abs_nonneg ε)).trans_lt small
  rw [Real.norm_eq_abs]
  exact (test_accuracy (base.restrict le_rfl hx.2) (hu.restrict le_rfl hx.2) jump ne hx.1 sub ca).trans
    (feedbackCost_mono ca small hx)

end Nine
end
end APulso
