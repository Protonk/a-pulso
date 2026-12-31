import Water.Stress

/-! One column at fixed depth. The clock is the decay time of the
first cosine. The contact reads the column without pushing it. -/

namespace Water.DepthProbe

section Arithmetic
variable {R : Type} [Sub R] [Mul R] [Div R]

def modeAverage (sine : R → R) (k l r : R) :=
  (sine (k*r) - sine (k*l)) / (k*(r-l))

def readout [Add R] [OfNat R 1] [OfNat R 2] (pi b q e₇ e₉ : R) :=
  2*q*(1+b*b)*(e₉-e₇)/pi
end Arithmetic

open Real
noncomputable section

private theorem integral (k l r : ℝ) (hk : k ≠ 0) :
    (∫ z in l..r, cos (k*z)) = (sin (k*r) - sin (k*l))/k := by
  have d (z : ℝ) : HasDerivAt (fun x => sin (k*x)/k) (cos (k*z)) z := by
    convert (((hasDerivAt_id' z).const_mul k).sin.div_const k) using 1
    all_goals first | rfl | field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => d z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Project a nonconstant cosine onto a slab by integration. -/
theorem modeAverage_eq (k l r : ℝ) (hk : k ≠ 0) :
    Stress.average (fun z => cos (k*z)) l r = modeAverage sin k l r := by
  rw [Stress.average, integral k l r hk, modeAverage, div_mul_eq_div_div]

def profile (q t z : ℝ) :=
  7*q*exp (-49*t)*cos (7*z) + 9*q*exp (-81*t)*cos (9*z)

private def primitive (q t z : ℝ) :=
  q*(exp (-49*t)*sin (7*z) + exp (-81*t)*sin (9*z))

private theorem average (q t l r : ℝ) :
    Stress.average (profile q t) l r = (primitive q t r - primitive q t l)/(r-l) := by
  unfold Stress.average profile primitive
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral 7 l r (by norm_num), integral 9 l r (by norm_num)]
  ring

private theorem boundary (q : ℝ) (i : ℕ) : primitive q 0 (i*π/8) = 0 := by
  rw [primitive, show 7*(i*π/8) = i*(2*π) - 9*(i*π/8) by ring, sin_nat_mul_two_pi_sub]
  simp

/-- Any pair of quarter boundaries, including those of either half,
encloses zero signed momentum at release. -/
theorem hidden (q : ℝ) (i j : ℕ) :
    Stress.average (profile q 0) (i*π/8) (j*π/8) = 0 := by
  rw [average, boundary, boundary, sub_zero, zero_div]

def hoop (u : ℝ → ℝ) :=
  let upper := Stress.average u 0 (π/4)
  let lower := Stress.average u (π/4) (π/2)
  contactBlend (tilt (√2)) ((upper+lower)/2) ((upper-lower)/2)

/-- Use Freeboard's original two contact weights even when evolving
the full profile. The ninth cosine decays faster than the seventh. -/
theorem hoop_eq (q t : ℝ) :
    hoop (profile q t) = readout π (tilt (√2)) q (exp (-49*t)) (exp (-81*t)) := by
  have upper : primitive q t (π/4) = q*(√2/2)*(exp (-81*t) - exp (-49*t)) := by
    rw [primitive, show 7*(π/4) = 2*π - π/4 by ring,
      show 9*(π/4) = π/4 + 2*π by ring, sin_two_pi_sub, sin_add_two_pi, sin_pi_div_four]
    ring
  have both : primitive q t (π/2) = q*(exp (-81*t) - exp (-49*t)) := by
    rw [primitive, show 7*(π/2) = ↑(2:ℕ)*(2*π) - π/2 by push_cast; ring,
      show 9*(π/2) = π/2 + ↑(2:ℕ)*(2*π) by push_cast; ring,
      sin_nat_mul_two_pi_sub, sin_add_nat_mul_two_pi, sin_pi_div_two]
    ring
  dsimp only [hoop, contactBlend, readout, tilt]
  rw [average, average, upper, both, show primitive q t 0 = 0 by simp [primitive],
    show π/2-π/4 = π/4 by ring]
  field_simp
  ring

theorem detected {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    hoop (profile q t) < 0 ∧ 0 < hoop (profile (-q) t) := by
  have decay : exp (-81*t) - exp (-49*t) < 0 :=
    sub_neg.mpr (exp_lt_exp.mpr (by linarith))
  have gain : 0 < 1 + tilt (√2) * tilt (√2) := by nlinarith [sq_nonneg (tilt (√2))]
  rw [hoop_eq, hoop_eq, readout, readout]
  constructor
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) decay) pi_pos
  rw [mul_neg, neg_mul, neg_mul, neg_div]
  exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) decay) pi_pos)

/-- A different sensor with exactly the same two half averages. -/
def weight (z : ℝ) := π/2 * cos z

theorem weight_halves :
    Stress.average weight 0 (π/4) = 1 + tilt (√2) ∧
    Stress.average weight (π/4) (π/2) = 1 - tilt (√2) := by
  unfold Stress.average weight tilt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_cos, sin_pi_div_two, sin_pi_div_four, sin_zero,
    show π/2-π/4 = π/4 by ring]
  constructor <;> field_simp <;> ring

/-- The smooth contact sees only the first cosine, absent at all times. -/
theorem smooth_zero (q t : ℝ) :
    Stress.average (fun z => profile q t z * weight z) 0 (π/2) = 0 := by
  let a := 7*q*exp (-49*t)*π/4
  let b := 9*q*exp (-81*t)*π/4
  have expand (z : ℝ) : profile q t z * weight z =
      a * cos (2*3*z) + (a+b) * cos (2*4*z) + b * cos (2*5*z) := by
    have l := Stress.product (7*z) z
    have r := Stress.product (9*z) z
    unfold profile weight a b
    rw [show 7*z-z = 2*3*z by ring, show 7*z+z = 2*4*z by ring] at l
    rw [show 9*z-z = 2*4*z by ring, show 9*z+z = 2*5*z by ring] at r
    linear_combination 7*q*exp (-49*t)*π/2*l + 9*q*exp (-81*t)*π/2*r
  unfold Stress.average
  simp_rw [expand]
  repeat rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have l := Surface.even_wave 3 (by decide) a
  have m := Surface.even_wave 4 (by decide) (a+b)
  have r := Surface.even_wave 5 (by decide) b
  push_cast at l m r
  rw [l, m, r, add_zero, add_zero, zero_div]

end
end Water.DepthProbe
