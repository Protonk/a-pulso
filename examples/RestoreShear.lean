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

/-- At the half-amplitude date the coast preserves the discounted reading.
The restoring kick brings the fresh reading back to its initial value. -/
theorem restore_half :
    let h := log 2
    let p := pathWeight (fun t => exp (-t)) h
    let before := heatShear h
    let after := addKick before (shearState (1/2))
    after = shearState 1 ∧ p = exp (-3/8) ∧
      observable before = exp (-1/8) ∧ p * observable before = exp (-1/2) ∧
      observable after = exp (-1/2) ∧ p * observable after = exp (-7/8) := by
  have half : exp (-(log 2)) = 1/2 := by
    rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2), one_div]
  have back := (restore (log_pos (by norm_num : (1:ℝ) < 2))).1
  rw [half, show (1:ℝ) - 1/2 = 1/2 by norm_num] at back
  dsimp only
  rw [back, heat_weight, heatShear, half, shear_observable, shear_observable,
    ← exp_add, ← exp_add]
  norm_num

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

open Toromi Toromi.SuccessorProcedure Toromi.EndpointConversion Filter Set
open scoped Topology

/-- For the unit force, a cell from s to t delivers amplitude t − s.
The canonical primitive is the shear with amplitude equal to the clock. -/
theorem unit_primitive {H : ℝ} (hH : 0 ≤ H) :
    Primitive.path (fun _ => shearState 1) hH = shearState := by
  funext t
  apply Subtype.ext
  funext k
  change Primitive.read k (∫ _ in (0 : ℝ)..t, Primitive.encode (shearState 1)) =
    t • coefficients shearTable k
  rw [intervalIntegral.integral_const, sub_zero, map_smul, Primitive.read_encode]
  change t • (1 : ℝ) • coefficients shearTable k = _
  rw [one_smul]

theorem stationary_arc (τ : ℝ) :
    Arc (fun _ => shearState 1) (fun _ => (shearState 1).val) 0 τ :=
  ⟨(stationary τ).regular, (stationary τ).equation⟩

/-- At the instant of insertion only the extra amplitude jumps. -/
theorem shear_jump (τ z : ℝ) :
    shearState (1 + z * exp (-(τ - τ))) = addKick (shearState 1) (shearState z) := by
  rw [sub_self, neg_zero, exp_zero, mul_one]
  apply Subtype.ext
  exact add_smul (1 : ℝ) z (coefficients shearTable)

/-- After the insertion the same unit force sustains the background,
while the excess amplitude decays at rate one. -/
theorem shear_after_kick (τ z H : ℝ) :
    Arc (fun t => shearState (1 + z * exp (-(t - τ)))) (fun _ => (shearState 1).val) τ H where
  regular := by
    have linear (x : ℝ) : hilbert3 (shearState x) = x • hilbert3 (shearState 1) := by
      apply lp.ext
      funext k
      change Sobolev.length k ^ 3 • x • coefficients shearTable k =
        x • Sobolev.length k ^ 3 • (1 : ℝ) • coefficients shearTable k
      rw [one_smul, smul_comm]
    apply ContinuousOn.congr (f := fun t => (1 + z * exp (-(t - τ))) • hilbert3 (shearState 1))
    · fun_prop
    · exact fun _ _ => linear _
  equation := by
    intro t _ k
    rw [shear_vector]
    have de : HasDerivAt (fun s => exp (-(s - τ))) (-exp (-(t - τ))) t := by
      simpa using (((hasDerivAt_id' t).sub_const τ).neg.exp)
    have dr : HasDerivAt (fun s => 1 + z * exp (-(s - τ))) (-(1 + z * exp (-(t - τ))) + 1) t := by
      rw [show -(1 + z * exp (-(t - τ))) + 1 = z * -exp (-(t - τ)) by ring]
      exact (de.const_mul z).const_add 1
    change HasDerivWithinAt _ (_ + (1 : ℝ) • coefficients shearTable k) (Ici t) t
    rw [← add_smul]
    exact (dr.smul_const (coefficients shearTable k)).hasDerivWithinAt

/-- For any vanishing mesh, insert the signed shear at a fixed physical
time. The fresh switch-off reading converges even at the two endpoints. -/
theorem edited_shear_tendsto {ι : Type*} {l : Filter ι} {size : ι → ℝ} {H τ : ℝ}
    (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0)) (ht : τ ∈ Icc 0 H) (z : ℝ) :
    Tendsto (fun i => fresh ((p i).edited shearState (shearState z) τ) (shearState 1)) l
      (𝓝 (exp (-(1 + z * exp (-(H - τ))) ^ 2 / 2))) := by
  have result := Mesh.edited_tendsto (g := fun _ => shearState 1)
    (v := fun _ => shearState 1) (u := fun t => shearState (1 + z * exp (-(t - τ))))
    (d := shearState z) p fine (ht.1.trans ht.2) continuousOn_const ht
    (stationary_arc τ) (shear_after_kick τ z H) (shear_jump τ z)
  simpa only [unit_primitive, shear_observable] using result

end APulso.Example
