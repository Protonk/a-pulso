import APulso.TimeContinuationStep
import APulso.RecipientWindow
import Toromi.OpeningWeightFlow

/-! The real diameter of a time disc tracks a piece of the existing coast. -/

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Toromi.Lifetime Set
noncomputable section

/-- Only the values on the real axis will be used. -/
def coast (a : State) (b : ℝ) (z : ℂ) : Coeffs :=
  (PeriodicIVP.flow.value a (b + z.re)).val

theorem coast_step {a : State} {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (live : b+t ∈ (flowPrefix a).attained) (k : Lattice) :
    coast a b t k = step (coast a b 0) (coast a b) t k := by
  let w := PeriodicIVP.flow.value a
  let F := fun x : ℝ => Real.exp (-(t-x) * length k ^ 2) •
    bilinear (w (b+x)).val (w (b+x)).val k
  have scale := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) F t
  rw [zero_mul,one_mul] at scale
  rw [step]
  simp only [coast,Complex.ofReal_re,Complex.zero_re,add_zero]
  rw [OpeningWeight.duhamel_from _ _ _ hb ht live.2,←scale]
  congr 1
  · rw [←Complex.coe_smul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [Complex.coe_smul]
  apply congrArg (t • ·)
  apply intervalIntegral.integral_congr
  intro s _
  simp only [F,Complex.real_smul,←Complex.ofReal_mul,Complex.ofReal_re]
  rw [quad_eq (w (b+s*t)).property.1.2.2,←Complex.coe_smul,Complex.ofReal_exp]
  rw [show -(t-s*t) * length k ^ 2 = -(1-s)*t*length k ^ 2 by ring]
  simp only [Complex.ofReal_mul,Complex.ofReal_neg]

end
end APulso.TimeContinuation
