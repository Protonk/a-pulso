import APulso.Heat
import Toromi.LifetimeScalingFlow
import Toromi.LifetimeCertificateCut

/-! Scaled cosine shears as actual attained Toromi trajectories.
Cancellation tests identify the whole velocity at a join. -/

namespace APulso.Shear
open Toromi Toromi.Lifetime Toromi.Lifetime.Certificate Toromi.GlobalControl
open Toromi.PeriodicStability Toromi.SuccessorProcedure Toromi.Sobolev Real Set Filter
open scoped Topology
noncomputable section

variable {N : ℕ} (h : 0 < N)

/-- The shear (0,N a cos(Nx),0), whose inverse-frequency mass is |a|. -/
def wave (a : ℝ) := Scaling.state h (shearState a)

theorem wave_observable (a : ℝ) : observable (wave h a) = exp (-a^2 / 2) := by
  rw [wave, Scaling.observable_state, shear_observable]

theorem wave_size (a : ℝ) : minusOne (wave h a).val = |a| :=
  (Scaling.minusOne_rows h _).trans (shear_distance a)

private theorem scaled (a b : ℝ) : (wave h (b*a)).val = b • (wave h a).val := by
  change Scaling.rows N ((b*a) • EndpointConversion.coefficients shearTable) =
    b • Scaling.rows N (a • EndpointConversion.coefficients shearTable)
  funext k
  by_cases hk : k ∈ range (Scaling.key N)
  · obtain ⟨k,rfl⟩ := hk
    simp only [Scaling.rows_key h, Pi.smul_apply, mul_smul]
    exact smul_comm _ _ _
  · simp [Scaling.rows_outside _ hk]

private theorem eigen (a : ℝ) :
    vectorField 1 (wave h a).val = (-(N:ℝ)^2) • (wave h a).val := by
  change vectorField 1 (Scaling.rows N (shearState a).val) =
    (-(N:ℝ)^2) • Scaling.rows N (shearState a).val
  funext k
  by_cases hk : k ∈ range (Scaling.key N)
  · obtain ⟨k,rfl⟩ := hk
    rw [Scaling.vectorField_key h, shear_vector, Pi.smul_apply, Scaling.rows_key h]
    simp only [shearState, Pi.smul_apply, smul_smul]
    ring_nf
  · simp [Scaling.vectorField_outside _ hk, Scaling.rows_outside _ hk]

theorem wave_ray (a : ℝ) :
    HeatRay N (wave h a) (fun c => wave h (c*a)) |a| := by
  refine ⟨h, scaled h a, fun _ => eigen h _, ?_⟩
  exact (Scaling.wiener_rows h (shearState a).val).trans
    (congrArg (fun x : ℝ => N*x) (shear_mass a))

theorem wave_live (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : t ∈ (flowPrefix (wave h a)).attained :=
  ((wave_ray h a).coast ht).1

/-- Identify the actual unforced coast, including its full endpoint field. -/
theorem wave_flow (a : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    PeriodicIVP.flow.value (wave h a) T = wave h (exp (-(N:ℝ)^2 * T) * a) :=
  ((wave_ray h a).coast ht).2.1

theorem linear (x : ℝ) : (wave h x).val = x • (wave h 1).val := by
  simpa only [mul_one] using scaled h 1 x

theorem add_wave (x y : ℝ) : addKick (wave h x) (wave h y) = wave h (x + y) := by
  apply Subtype.ext
  change (wave h x).val + (wave h y).val = _
  rw [linear h x, linear h y, linear h (x + y), add_smul]

/-- At a shear state, restart gives the action from the two amplitudes. -/
theorem wave_action (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    flowAction (wave h x) t = (x^2 - (exp (-(N:ℝ)^2 * t) * x)^2) / 2 := by
  have restart := observable_restart (wave h x) (wave_live h x ht)
  rw [wave_flow h x ht, wave_observable, wave_observable, ← exp_add] at restart
  linarith only [exp_injective restart]

end
end APulso.Shear
