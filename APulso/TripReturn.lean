import APulso.TripDerivative
import APulso.TripModes
import APulso.TripSplit
import APulso.TripWork

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

/-- The part of the kick's nonlinear rate supplied by two odd rows. -/
def returning (A ε t : ℝ) : ℝ :=
  let o := O (PeriodicIVP.flow.value (initial A ε) t).val
  a (bilinear o o)

theorem returning_zero (A ε : ℝ) : returning A ε 0 = 0 := by
  simp [returning,PeriodicIVP.flow.initial,O_initial,Wave.cosine_bilinear,a]

theorem kick_velocity (A ε : ℝ) :
    E (vectorField 1 (initial A ε).val) = -(Wave.cosine kick ε).val := by
  have h := (split (initial A ε) (initial_even A ε)).1
  rw [E_initial,O_initial,Wave.cosine_bilinear,Wave.cosine_bilinear,add_zero] at h
  calc
    _ = PeriodicStability.laplacian (E (initial A ε).val) +
        E (bilinear (initial A ε).val (initial A ε).val) := by
      funext k
      simp only [E,vectorField,PeriodicStability.laplacian,one_smul,Pi.add_apply]
      split <;> simp
    _ = _ := by rw [E_initial,h,add_zero,Wave.cosine_laplacian,kick_length]; simp

private theorem quiet (ε : ℝ) :
    let y := (Wave.cosine kick ε).val
    bilinear (-y) y kick.k + bilinear y (-y) kick.k = 0 := by
  intro y
  rw [neg_left,neg_right,show bilinear y y = 0 from Wave.cosine_bilinear _ _]
  simp

theorem returning_rate (A ε : ℝ) :
    HasDerivWithinAt (returning A ε) (3/10 * A^2 * ε) (Ici 0) 0 := by
  let u := initial A ε
  have even := retained_deriv (fun k => k.2.1 % 4 = 0) u kick.k
  have eq (v : Coeffs) : retained (fun k => k.2.1 % 4 = 0) v = E v := rfl
  simp only [eq,u,kick_velocity,E_initial,quiet] at even
  have h := (nonlinear_deriv (initial A ε) kick.k).sub even
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 1
  have der := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0
    (read.hasFDerivAt.comp_hasDerivWithinAt 0 h)
  apply ((der.const_mul 2).congr_deriv (by
    rw [sub_zero]
    change 2 * ((bilinear (vectorField 1 u.val) u.val kick.k +
      bilinear u.val (vectorField 1 u.val) kick.k) 1).re = _
    unfold u
    rw [return_re]
    ring)).congr_of_eventuallyEq
  · have live : ∀ᶠ t in 𝓝 (0:ℝ), before (PeriodicIVP.flow.limit u) t := by
      have pos := PeriodicIVP.flow.positive u
      cases hlim : PeriodicIVP.flow.limit u with
      | none => simp [before]
      | some m =>
        filter_upwards [gt_mem_nhds (pos m hlim)] with t ht
        simpa [before] using ht
    filter_upwards [live.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have z := congrFun (split (PeriodicIVP.flow.value u t)
      ((initial_even A ε).propagates _ ht0 ht)).1 kick.k
    rw [Pi.add_apply] at z
    change bilinear _ _ kick.k = _ at z
    unfold returning a
    simp only [Function.comp_apply, Pi.sub_apply, u] at *
    rw [z,add_sub_cancel_left]
    rfl
  · simp [returning,PeriodicIVP.flow.initial,O_initial,E_initial,Wave.cosine_bilinear,
      initial_nonlinear,a,read]

end
end APulso.Trip
