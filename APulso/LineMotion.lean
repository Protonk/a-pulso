import APulso.TerminalRows

/-! A row of an attained motion pays for its own growth. The exact
balance retains both the time derivative and the heat term in square. -/

namespace APulso.LineMotion
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {s t : ℝ} {u g : ℝ → State}

private theorem square (a : ℝ) (y d : CVec) :
    a ^ 2 * (2 * inner ℝ y d) =
      ‖a ^ 2 • y + d‖ ^ 2 - (‖d‖ ^ 2 + a ^ 4 * ‖y‖ ^ 2) := by
  rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  ring

/-- At one row the sum of the derivative and the heat term is the
nonlinear coefficient plus the prescribed force. Integrating the
cross term gives the change in the weighted row norm. -/
theorem balance (arc : Arc u (fun r => (g r).val) s t) (st : s ≤ t)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc s t)) (p : Lattice) :
    length p ^ 2 * ‖(u t).val p‖ ^ 2 +
      (∫ r in s..t, ‖vectorField 1 (u r).val p + (g r).val p‖ ^ 2 +
        length p ^ 4 * ‖(u r).val p‖ ^ 2) =
      length p ^ 2 * ‖(u s).val p‖ ^ 2 +
        ∫ r in s..t, ‖bilinear (u r).val (u r).val p + (g r).val p‖ ^ 2 := by
  let y r := (u r).val p
  let d r := vectorField 1 (u r).val p + (g r).val p
  let A r := bilinear (u r).val (u r).val p + (g r).val p
  let loss r := ‖d r‖ ^ 2 + length p ^ 4 * ‖y r‖ ^ 2
  have eq (r : ℝ) : d r = A r - length p ^ 2 • y r := by
    simp only [d, A, y, vectorField, one_smul, PeriodicStability.laplacian]
    module
  have cy : ContinuousOn y (Icc s t) := OutputMass.row_cont arc.regular p
  have cg3 : ContinuousOn (fun r => hilbert3 (g r)) (Icc s t) :=
    ((lowerOperator 2).continuous.comp_continuousOn cg).congr fun _ _ => (Primitive.lower5 _).symm
  have cA : ContinuousOn A (Icc s t) :=
    (PairDuhamel.nonlinear_cont arc p).add (OutputMass.row_cont cg3 p)
  have cd : ContinuousOn d (Icc s t) :=
    (cA.sub (cy.const_smul (length p ^ 2))).congr (fun r _ => eq r)
  have cl : ContinuousOn loss (Icc s t) :=
    (cd.norm.pow 2).add ((cy.norm.pow 2).const_mul _)
  have D (r : ℝ) (hr : r ∈ Ioo s t) :
      HasDerivWithinAt (fun z => length p ^ 2 * ‖y z‖ ^ 2)
        (‖A r‖ ^ 2 - loss r) (Ioi r) r := by
    have der : HasDerivWithinAt y (d r) (Ici r) r := arc.equation r ⟨hr.1.le, hr.2⟩ p
    apply (der.norm_sq.const_mul (length p ^ 2)).Ioi_of_Ici.congr_deriv
    rw [show A r = length p ^ 2 • y r + d r by rw [eq]; abel]
    exact square _ _ _
  have E := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le st
    ((cy.norm.pow 2).const_mul (length p ^ 2)) D
    (((cA.norm.pow 2).sub cl).intervalIntegrable_of_Icc st)
  change (∫ r in s..t, ‖A r‖ ^ 2 - loss r) =
    length p ^ 2 * ‖y t‖ ^ 2 - length p ^ 2 * ‖y s‖ ^ 2 at E
  rw [intervalIntegral.integral_sub (f := fun z => ‖A z‖ ^ 2)
    ((cA.norm.pow 2).intervalIntegrable_of_Icc st)
    (cl.intervalIntegrable_of_Icc st)] at E
  change length p ^ 2 * ‖y t‖ ^ 2 + (∫ r in s..t, loss r) =
    length p ^ 2 * ‖y s‖ ^ 2 + ∫ r in s..t, ‖A r‖ ^ 2
  linarith only [E]

/-- A peak at any attained date is paid for by this same row. -/
theorem payment (arc : Arc u (fun r => (g r).val) s t) (st : s ≤ t)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc s t)) (p : Lattice) :
    length p ^ 2 * ‖(u t).val p‖ ^ 2 ≤ length p ^ 2 * ‖(u s).val p‖ ^ 2 +
      ∫ r in s..t, ‖bilinear (u r).val (u r).val p + (g r).val p‖ ^ 2 := by
  rw [← balance arc st cg p]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg st fun _ _ => by positivity)

end
end APulso.LineMotion
