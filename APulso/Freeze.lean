import APulso.Payoff
import Toromi.LifetimeComparisonProjection

/-! Freeze a comparison state. The residual is the cost of holding it
still. This gives a one-step test for attainment of an unforced horizon. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set MeasureTheory
noncomputable section

theorem stationary_price (v : State) :
    minusOne (vectorField 1 v.val) ≤ plusOne v.val + wiener v.val ^ 2 / 2 := by
  have z := (summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.2
  obtain ⟨s,b⟩ := wiener_self v
  apply le_trans _ (add_le_add le_rfl b)
  unfold plusOne
  rw [← z.tsum_add s]
  apply (field_mass v).tsum_le_tsum _ (z.add s)
  intro k
  rw [← laplacian_negative]
  simp only [negativeRow,vectorField,one_smul,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (inv_nonneg.mpr (norm_nonneg _))

/-- Any reference can certify a coast. Keep the actual residual in the
price, so cancellation within the vector field can help. -/
theorem frozen_coast (a v : State) {h : ℝ} (hh : 0 ≤ h)
    (budget : 3 * minusOne (a.val - v.val) +
      h * (3 * minusOne (vectorField 1 v.val) + wiener v.val ^ 2) < 1) :
    h ∈ (flowPrefix a).attained := by
  let r := minusOne (vectorField 1 v.val)
  let p := pathWeight (fun _ => wiener v.val)
  have rn : 0 ≤ r := minusOne_nonneg _
  have c : ContinuousOn p (Icc 0 h) := (pathWeight_regular hh continuousOn_const).1
  have bound : (∫ s in (0:ℝ)..h, p s * r) ≤ h * r := by
    have b : (∫ s in (0:ℝ)..h, p s * r) ≤ ∫ _ in (0:ℝ)..h, r := by
      apply intervalIntegral.integral_mono_on hh
        ((c.mul continuousOn_const).intervalIntegrable_of_Icc hh)
        (intervalIntegrable_const)
      intro s hs
      have hp : p s ≤ 1 := by
        simpa only [p,pathWeight_zero] using
          pathWeight_antitone (A := fun _ => wiener v.val) continuousOn_const
            (left_mem_Icc.mpr hh) hs hs.1
      exact mul_le_of_le_one_left rn hp
    simpa using b
  have lo : 1 - h * wiener v.val ^ 2 ≤ p h := by
    simpa [p,pathWeight,sub_eq_neg_add] using Real.add_one_le_exp (-(h * wiener v.val ^ 2))
  have e := stable_one.coast_residual a (fun _ => v) (fun _ => -vectorField 1 v.val)
    (fun _ => r) hh continuousOn_const continuousOn_const (fun _ _ => rn)
    (fun s _ k => by
      rw [Pi.neg_apply,add_neg_cancel]
      exact (hasDerivAt_const s (v.val k)).hasDerivWithinAt)
    (fun _ _ S => by
      have b := (field_mass v).sum_le_tsum S (fun k _ => negativeRow_nonneg _ k)
      simpa [r,minusOne,negativeRow] using b)
  dsimp only at e
  by_contra dead
  rw [coastValue_of_dead _ dead,zero_sub,abs_neg,mul_one] at e
  change |p h| ≤ 3 * minusOne (a.val - v.val) + 3 * ∫ s in (0:ℝ)..h, p s * r at e
  change 3 * minusOne (a.val - v.val) + h * (3 * r + wiener v.val ^ 2) < 1 at budget
  linarith only [lo,bound,budget,(le_abs_self _).trans e]

/-- A test in absolute Fourier amplitudes alone. -/
theorem frozen_coast_of_masses (a v : State) {h : ℝ} (hh : 0 ≤ h)
    (budget : 3 * minusOne (a.val - v.val) +
      h * (3 * plusOne v.val + 5 / 2 * wiener v.val ^ 2) < 1) :
    h ∈ (flowPrefix a).attained := by
  apply frozen_coast a v hh
  refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hh)) budget
  linarith only [stationary_price v]

end
end APulso
