import APulso.TripRead
import APulso.TripDerivative
import APulso.TripModes

namespace APulso.Trip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set Filter
open scoped Topology
noncomputable section

theorem second_rate (A ε : ℝ) :
    HasDerivWithinAt (fun t => a (vectorField 1 (PeriodicIVP.flow.value (initial A ε) t).val))
      (ε + 3/10 * A^2 * ε) (Ici 0) 0 := by
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 1
  have d := field_deriv (initial A ε) kick.k
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0
    (proj.hasFDerivAt.comp_hasDerivWithinAt 0 d)
  apply (h.const_mul 2).congr_deriv
  let u := (initial A ε).val
  let v := vectorField 1 u
  change 2 * ((PeriodicStability.laplacian v kick.k +
    (bilinear v u kick.k + bilinear u v kick.k)) 1).re = _
  rw [PiLp.add_apply,Complex.add_re,return_re]
  have r : u kick.k = ((ε:ℂ)/2) • kick.v := by
    unfold u initial addKick
    change Wave.rows shear ((A:ℂ)/2) kick.k + Wave.rows kick ((ε:ℂ)/2) kick.k = _
    rw [Wave.rows_off shear _ (by decide),Wave.rows_pos,zero_add]
  have b : bilinear u u kick.k = 0 := initial_nonlinear A ε
  have vk : v kick.k = -(length kick.k)^2 • u kick.k := by
    change vectorField 1 u kick.k = _
    rw [vectorField,b,one_smul,add_zero,PeriodicStability.laplacian]
  rw [PeriodicStability.laplacian,vk,kick_length,r]
  simp [kick]
  ring

theorem early_upper {A ε : ℝ} (hA : A ≠ 0) (he : ε ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (PeriodicIVP.flow.value (initial A ε) t).val upper.k ≠ 0 := by
  have d := OpeningWeight.coefficient_right PeriodicIVP.flow (initial A ε) upper.k le_rfl
    (PeriodicIVP.flow.positive _)
  rw [PeriodicIVP.flow.initial] at d
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (d.mono Ioi_subset_Ici_self)
  have quiet : (initial A ε).val upper.k = 0 := by
    change Wave.rows shear ((A:ℂ)/2) upper.k + Wave.rows kick ((ε:ℂ)/2) upper.k = 0
    rw [Wave.rows_off shear _ (by decide),Wave.rows_off kick _ (by decide),zero_add]
  filter_upwards [lim.eventually (isOpen_ne.mem_nhds (upper_ne hA he))] with t ht
  intro h
  simp [slope_def_module,PeriodicIVP.flow.initial,quiet,h] at ht

end
end APulso.Trip
