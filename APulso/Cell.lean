import APulso.Offset
import APulso.Transport

/-! Compare the discount on the corrected path to the one on the forced
path. The anchor c can precede the start s of the piece. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set MeasureTheory
variable {v P : ℝ → State} {f : ℝ → Coeffs} {L U H F M h c s t : ℝ}

/-- The action-density error depends on the time since the cell's
left endpoint, including any part preceding this piece. -/
private theorem offset_density (data : Input f P H F) (mass : wiener (v t).val ≤ M)
    (hc : 0 ≤ c) (hct : c ≤ t) (ht : t ≤ H) (short : t-c ≤ h) :
    |wiener (offset v P c t).val ^ 2 - wiener (v t).val ^ 2| ≤ cellRate H F M * h := by
  have diff := wiener_gap (v t) (offset v P c t)
  rw [show (v t).val - (offset v P c t).val = (P t).val - (P c).val from
    sub_sub_cancel _ _] at diff
  have err := diff.trans (data.mass c t hc hct ht)
  have large := err.trans (mul_le_mul_of_nonneg_left (by linarith : t-c ≤ H) data.nonneg)
  have nn (a : State) : 0 ≤ wiener a.val := tsum_nonneg fun _ => norm_nonneg _
  have sum := add_nonneg (nn (offset v P c t)) (nn (v t))
  have upper : wiener (offset v P c t).val + wiener (v t).val ≤ 1 + 2*M + F*H := by
    linarith only [mass, (abs_le.mp large).1]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg sum, abs_sub_comm, cellRate, mul_assoc]
  exact mul_le_mul upper (err.trans (mul_le_mul_of_nonneg_left short data.nonneg))
    (abs_nonneg _) (sum.trans upper)

private theorem weight_difference {X Y : ℝ → ℝ} {T E : ℝ} (ht : 0 ≤ T)
    (cx : ContinuousOn X (Icc 0 T)) (cy : ContinuousOn Y (Icc 0 T))
    (gap : ∀ x ∈ Icc 0 T, |X x ^ 2 - Y x ^ 2| ≤ E) :
    |pathWeight X T - pathWeight Y T| ≤ E * T := by
  have nn (f : ℝ → ℝ) : 0 ≤ ∫ x in 0..T, f x ^ 2 :=
    intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
  apply (Transport.exp_gap (nn X) (nn Y)).trans
  rw [← intervalIntegral.integral_sub (f := fun x => X x ^ 2) (g := fun x => Y x ^ 2)
    ((cx.pow 2).intervalIntegrable_of_Icc ht)
    ((cy.pow 2).intervalIntegrable_of_Icc ht)]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  calc
    _ ≤ ∫ _ in (0:ℝ)..T, E := intervalIntegral.integral_mono_on ht
      (((cx.pow 2).sub (cy.pow 2)).abs.intervalIntegrable_of_Icc ht)
      intervalIntegrable_const gap
    _ = E * T := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- A subinterval of a cell uses the same anchor for both the force
correction and the discount estimate, even if c is earlier than L. -/
theorem Arc.segment_gap (hv : Arc v f L U) (data : Input f P H F)
    (mass : ∀ x ∈ Icc L U, wiener (v x).val ≤ M)
    (hc : 0 ≤ c) (hcs : c ≤ s) (hL : L ≤ s) (hst : s ≤ t) (hU : t ≤ U)
    (ht : t ≤ H) (short : t-c ≤ h) :
    |pathWeight (fun x => wiener (segment v P c s x).val) (t-s) - arcWeight v s t| ≤
      cellRate H F M * h * (t-s) := by
  obtain ⟨_, forced⟩ := hv.segment_forced data mass hc hcs hL hst hU ht short
  have cv := (path_masses hv.regular (fun x _ => (v x).property.1.1) (fun _ _ _ => rfl)).2.1
  have co := (path_masses forced.regular
    (fun x _ => (segment v P c s x).property.1.1) (fun _ _ _ => rfl)).2.1
  have shift : MapsTo (fun x => s+x) (Icc 0 (t-s)) (Icc L U) :=
    fun x hx => ⟨hL.trans (le_add_of_nonneg_right hx.1), by linarith only [hx.2, hU]⟩
  have rebase : arcWeight v s t = pathWeight (fun x => wiener (v (s+x)).val) (t-s) := by
    rw [arcWeight, pathWeight,
      intervalIntegral.integral_comp_add_left (fun x => wiener (v x).val ^ 2) s, add_zero,
      add_sub_cancel]
  rw [rebase]
  apply weight_difference (sub_nonneg.mpr hst) co (cv.comp (by fun_prop) shift)
  intro x hx
  have endTime : s+x ≤ t := by linarith only [hx.2]
  exact offset_density data (mass _ (shift hx)) hc (hcs.trans (le_add_of_nonneg_right hx.1))
    (endTime.trans ht) ((sub_le_sub_right endTime c).trans short)

end APulso
