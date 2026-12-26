import APulso
import Toromi.LifetimeCertificateCut

namespace APulso.Example
open Toromi.Lifetime Toromi.Lifetime.Certificate Toromi.GlobalControl Real

/-- One step of `shear.py`. Restoring the unit shear restores the state,
but the discounted switch-off value strictly decreases. -/
theorem restore {h : ℝ} (hh : 0 < h) :
    let δ := 1 - exp (-h)
    let p := exp (-(1 - exp (-h)^2) / 2)
    let u := shearState 1
    addKick (heatShear h) (shearState δ) = u ∧
      0 < observable u - p * observable u ∧
      observable u - p * observable u ≤ 3 * p * δ := by
  intro δ p u
  have back : addKick (heatShear h) (shearState δ) = u := by
    apply Subtype.ext
    change exp (-h) • _ + δ • _ = (1 : ℝ) • _
    rw [← add_smul, show exp (-h) + δ = 1 by unfold δ; ring]
  have decay : exp (-h) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hp : p < 1 := by
    apply exp_lt_one_iff.mpr
    nlinarith [exp_pos (-h)]
  refine ⟨back, sub_pos.mpr (mul_lt_of_lt_one_left ?_ hp), ?_⟩
  · unfold u
    rw [shear_observable]
    exact exp_pos _
  · have coast : observable u = p * observable (heatShear h) := by
      simpa only [heat_weight, heatShear, neg_zero, exp_zero] using heat_segment hh.le
    have kick := kick_bound (heatShear h) (shearState δ)
    rw [back, shear_distance, abs_of_pos (show 0 < δ from sub_pos.mpr decay)] at kick
    linarith only [coast, mul_le_mul_of_nonneg_left (abs_le.mp kick).1
      (show 0 ≤ p from (exp_pos _).le)]

/-- The limiting velocity and force are both the unit shear. The force
cancels viscous decay at every signed key and its price rate is one. -/
theorem stationary (H : ℝ) :
    ForcedOn (fun _ => shearState 1) (fun _ => (shearState 1).val) (fun _ => 1) H where
  regular := continuousOn_const
  continuous_price := continuousOn_const
  nonneg := fun _ _ => zero_le_one
  equation := by
    intro t _ k
    rw [shear_vector]
    simp only [shearState, Pi.smul_apply, neg_smul, neg_add_cancel]
    exact hasDerivWithinAt_const _ _ _
  price := by
    intro t _ S
    have h := (shearState 1).property
    have reg := Toromi.PeriodicStability.lower_order h.1.1 (by decide : 3 ≤ 5) h.2
    have summ := (summable_masses h.1.1 reg).1
    apply (summ.sum_le_tsum S (fun _ _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (norm_nonneg _))).trans
    exact (shear_distance 1).le.trans (by norm_num)

end APulso.Example
