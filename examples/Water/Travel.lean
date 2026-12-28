import Water.Surface

/-! Follow the signed current through a whole fixed-depth viscous step.
The clock runs from zero to t. Interpolating columns and choosing the
horizontal point at which to sample them are separate numerical choices. -/

namespace Water.Travel
section Arithmetic
variable {R : Type} [Div R]

/-- expm1 is evaluated without subtracting two nearly equal numbers. -/
def decayMean [Neg R] [OfNat R 1] (atZero : R → R → R → R) (expm1 : R → R) (t : R) :=
  atZero t 1 (-expm1 (-t) / t)

def weights [Mul R] [OfNat R 9] (mean : R → R) (t : R) :=
  (mean t, mean (9*t))

def surfaceMean [Add R] [Sub R] [Mul R]
    [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4]
    (pi rootTwo first third m s : R) :=
  let ab := reconstruct pi rootTwo m s
  ab.1 * first + ab.2 * third

def bilinear [Add R] [Sub R] [Mul R] [OfNat R 1] (x y a b c d : R) :=
  (1-y)*((1-x)*a + x*b) + y*((1-x)*c + x*d)
end Arithmetic

open APulso Toromi Toromi.GlobalControl Toromi.SuccessorProcedure Toromi.TorusSeries Real
noncomputable section

def weight (t : ℝ) :=
  decayMean (fun x a b => if x = 0 then a else b) (fun x => exp x - 1) t

theorem weight_eq (t : ℝ) :
    weight t = ∫ r in (0:ℝ)..1, exp (-t*r) := by
  by_cases ht : t = 0
  · simp [ht,weight,decayMean]
  have d (r : ℝ) : HasDerivAt (fun x => exp (-t*x)/(-t)) (exp (-t*r)) r := by
    apply (((hasDerivAt_id' r).const_mul (-t)).exp.div_const (-t)).congr_deriv
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [weight,decayMean,ht]
  ring

/-- Average at the surface of the attained Navier–Stokes coast, for any
two velocity moments. Multiply by the physical step duration for travel. -/
theorem integrated (m s t : ℝ) (ht : 0 ≤ t) :
    let w := weights weight t
    surfaceMean π (√2) w.1 w.2 m s =
      ∫ r in (0:ℝ)..1, columnVelocity (t*r) ![0,0,0] m s := by
  dsimp only [weights]
  let ab := amplitudes m s
  have read (r : ℝ) (hr : r ∈ Set.uIcc (0:ℝ) 1) :
      columnVelocity (t*r) ![0,0,0] m s =
        ab.1 * exp (-t*r) + ab.2 * exp (-(9*t)*r) := by
    rw [Set.uIcc_of_le zero_le_one] at hr
    unfold columnVelocity
    dsimp only
    rw [(Column.coast _ _ _ (mul_nonneg ht hr.1)).2,Column.read_profile]
    simp [angle,Fin.sum_univ_three,ab,neg_mul,mul_assoc]
  rw [intervalIntegral.integral_congr read,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,← weight_eq,← weight_eq]
  rfl

/-- The two averaged modes also supply the averaged moments in Surface.along. -/
theorem moments (m s a b : ℝ) :
    let c := middle a b
    let d := crossWeight (√2) a b
    surfaceMean π (√2) a b m s =
      surfaceVelocity π (√2) (meanStep c d m s) (shearStep c d m s) := by
  simp only [surfaceMean,reconstruct,surfaceVelocity,tilt,meanStep,shearStep,middle,crossWeight]
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- Each corner may have its own clock. Interpolate the averaged momenta
first and divide by the interpolated depth h. The same rule for the
two moments gives the reading used in Surface.along. -/
theorem sample (x y h : ℝ) (a b c d : ℝ × ℝ) :
    let read := fun p : ℝ × ℝ => surfaceVelocity π (√2) p.1 p.2
    bilinear x y (read a) (read b) (read c) (read d) / h =
      surfaceVelocity π (√2) (bilinear x y a.1 b.1 c.1 d.1 / h)
        (bilinear x y a.2 b.2 c.2 d.2 / h) := by
  simp only [bilinear,surfaceVelocity]
  ring

end
end Water.Travel
