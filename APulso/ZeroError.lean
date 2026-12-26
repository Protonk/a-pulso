import APulso.Disturbance

/-! A zero initial error governed by heat stays zero when the
inverse-frequency norm of its source costs at most a bounded multiple
of its Wiener mass. No smallness assumption enters this criterion. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.Lifetime Set
noncomputable section

variable {s t K : ℝ}

private theorem integral_zero {X : ℝ → ℝ} (st : s ≤ t)
    (cx : ContinuousOn X (Icc s t)) (nn : ∀ r, 0 ≤ X r)
    (bd : ∀ r ∈ Icc s t, X r ≤ ∫ z in s..r, K^2 * X z) :
    ∀ r ∈ Icc s t, X r = 0 := by
  let G := IccExtend st (fun r : Icc s t => K^2 * X r)
  have cg : Continuous G :=
    (continuousOn_iff_continuous_domRestrict.mp (cx.const_mul (K^2))).Icc_extend'
  have agree (r : ℝ) (hr : r ∈ Icc s t) : G r = K^2 * X r := IccExtend_of_mem st _ hr
  let P (r : ℝ) := ∫ z in s..r, G z
  have deriv (r : ℝ) : HasDerivAt P (G r) r := intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable s r) cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have upper (r : ℝ) (hr : r ∈ Icc s t) : X r ≤ P r := by
    apply (bd r hr).trans_eq
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.1]
    exact fun z hz => (agree z (Icc_subset_Icc_right hr.2 hz)).symm
  have zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K^2)
    (continuous_iff_continuousAt.mpr (fun r => (deriv r).continuousAt)).continuousOn
    (a := s) (b := t) (fun r _ => (deriv r).hasDerivWithinAt) (by simp [P]) (by
      intro r hr
      have mem : r ∈ Icc s t := ⟨hr.1, hr.2.le⟩
      rw [agree _ mem, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (nn _))]
      exact mul_le_mul_of_nonneg_left ((upper r mem).trans (le_abs_self _)) (sq_nonneg _))
  exact fun r hr => le_antisymm ((upper r hr).trans_eq (zero r hr)) (nn r)

private theorem absorb (K : ℝ) (e : State) :
    K * wiener e.val ≤ K^2 * minusOne e.val + plusOne e.val := by
  have z : 0 ≤ plusOne e.val :=
    tsum_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
  have x := minusOne_nonneg e.val
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sq_nonneg _) x) z)
  have h := mul_le_mul_of_nonneg_left (wiener_interpolation e) (sq_nonneg K)
  nlinarith only [h, sq_nonneg (K^2 * minusOne e.val - plusOne e.val),
    sq_nonneg (K^2 * minusOne e.val + plusOne e.val)]

/-- The dissipation in the integrated Wiener inequality absorbs the
source up to a multiple of the inverse-frequency norm. -/
theorem heat_error_zero {e : ℝ → State} {n : ℝ → Coeffs}
    (ce : ContinuousOn (fun r => hilbert3 (e r)) (Icc s t))
    (de : ∀ r ∈ Ico s t, ∀ k, HasDerivWithinAt (fun y => (e y).val k)
      ((-(length k)^2) • (e r).val k + n r k) (Ici r) r)
    (price : ∀ r ∈ Ico s t, NegativeBound (n r) (K * wiener (e r).val))
    (init : (e s).val = 0) :
    ∀ r ∈ Icc s t, minusOne (e r).val = 0 := by
  have masses := path_masses ce (fun r _ => (e r).property.1.1) (fun _ _ _ => rfl)
  have sums (r : ℝ) := summable_masses (e r).property.1.1
    (lower_order (e r).property.1.1 (by decide : 3 ≤ 5) (e r).property.2)
  intro x hx
  refine integral_zero (K := K) (hx.1.trans hx.2) masses.1
    (fun _ => minusOne_nonneg _) ?_ x hx
  intro r hr
  have sub : Icc s r ⊆ Icc s t := Icc_subset_Icc_right hr.2
  have sub' : Ico s r ⊆ Ico s t := Ico_subset_Ico_right hr.2
  have cx := (masses.1.mono sub).const_mul (K^2)
  have cz := masses.2.2.mono sub
  have rows (k : Lattice) : ContinuousOn (fun y => (e y).val k) (Icc s r) := by
    let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
    apply (read.continuous.comp_continuousOn (ce.mono sub)).congr
    exact fun y _ => (PeriodicL2.unweight_modes (e y).property.1.1 (fun _ => rfl) k).symm
  have bound := integrated_wiener (w := fun y => (e y).val) (force := n) hr.1 rows
    (cx.add cz) (fun y _ => (sums y).1) (fun y _ => (sums y).2.2) cz
    (fun y hy => de y (sub' hy)) (fun y hy => (price y (sub' hy)).mono (absorb K (e y)))
  simp only [Pi.add_apply] at bound
  rw [intervalIntegral.integral_add (cx.intervalIntegrable_of_Icc hr.1)
    (cz.intervalIntegrable_of_Icc hr.1), init,
    show minusOne 0 = 0 by simp [minusOne, negativeRow], zero_add] at bound
  exact le_of_add_le_add_right bound

end
end APulso
