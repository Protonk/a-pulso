import APulso.Pulse
import Toromi.GlobalControlTransport

/-! Toromi's H³ transport inequality on one attained coast. Keeping the
discount on the left makes the estimate compose across kicks. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set
noncomputable section

theorem coast_h3 (a : State) {t : ℝ} (live : t ∈ (flowPrefix a).attained) :
    Real.exp (-flowAction a t) ^ 32 * ‖hilbert3 (PeriodicIVP.flow.value a t)‖ ≤
      ‖hilbert3 a‖ := by
  let V (r : ℝ) := hilbert3 (PeriodicIVP.flow.value a r)
  let E (r : ℝ) := ‖V r‖ ^ 2
  have t0 : 0 ≤ t := live.1
  have c := density_cont a t0 live.2
  let W := IccExtend t0 (fun r : Icc 0 t => flowDensity a r)
  have cw : Continuous W := (continuousOn_iff_continuous_domRestrict.mp c).Icc_extend'
  have agree (r : ℝ) (hr : r ∈ Icc 0 t) : W r = flowDensity a r := IccExtend_of_mem t0 _ hr
  let A (r : ℝ) := ∫ x in 0..r, W x
  have ad (r : ℝ) : HasDerivAt A (W r) r := intervalIntegral.integral_hasDerivAt_right
    (cw.intervalIntegrable 0 r) cw.stronglyMeasurable.stronglyMeasurableAtFilter cw.continuousAt
  have hA : A t = flowAction a t := intervalIntegral.integral_congr (by
    rw [uIcc_of_le t0]; exact fun r hr => agree r hr)
  have each (r : ℝ) (hr : r ∈ Ico 0 t) := transport_derivative
    (PeriodicIVP.flow.equation a r hr.1 (fun m hm => hr.2.trans (live.2 m hm)))
  choose d hd bd using each
  let slope (r : ℝ) := if h : r ∈ Ico 0 t then d r h else 0
  have paid := h3_paid (H := E) (A := A) (W := flowDensity a) (D := slope) t0
    ((PeriodicIVP.flow.continuous3 a t t0 live.2).norm.pow 2)
    (continuous_iff_continuousAt.mpr (fun r => (ad r).continuousAt)).continuousOn
    (by simp [A]) (sq_nonneg _) hA.le
    (fun r hr => by simpa only [E,V,slope,dif_pos hr] using hd r hr)
    (fun r hr => by rw [←agree r ⟨hr.1,hr.2.le⟩]; exact (ad r).hasDerivWithinAt)
    (fun r hr => by simpa only [E,V,flowDensity,slope,dif_pos hr] using bd r hr)
  simp only [E, V, PeriodicIVP.flow.initial] at paid
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
  apply (mul_le_mul_of_nonneg_left paid (Real.exp_pos _).le).trans
  rw [← mul_assoc, mul_comm _ (‖hilbert3 a‖ ^ 2), mul_assoc, ← Real.exp_add]
  norm_num

end
end APulso
