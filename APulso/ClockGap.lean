import APulso.ActionSamples
import APulso.AtTime
import APulso.Fresh
import APulso.LateKick

/-! Rounding an insertion to the terminal clock can change the fresh
reading by a fixed amount. The original history is one coast at rest. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Real
open scoped Topology
noncomputable section
variable {T r δ : ℝ}

theorem still_coast {t : ℝ} (ht : 0 ≤ t) :
    t ∈ (flowPrefix still).attained ∧ PeriodicIVP.flow.value still t = still ∧
      flowAction still t = 0 := by
  obtain ⟨_, _, p, _⟩ := exists_directions 1 0
  simpa [single_still] using (single_ray (p 0) 0).coast ht

def idle (ht : 0 < T) : History still (PeriodicIVP.flow.value still T) :=
  History.start.coast T (still_coast ht.le).1

theorem idle_data (ht : 0 < T) :
    (idle ht).elapsed = T ∧ (idle ht).action = 0 ∧ (idle ht).kickMass = 0 := by
  simp [idle, History.elapsed, History.action, History.kickMass, (still_coast ht.le).2.2]

/-- The original action has the common modulus zero. -/
theorem idle_controlled (ht : 0 < T) : (idle ht).Controlled (fun _ => 0) := by
  intro x y lo _ hi
  have left := (idle ht).accrued_mono lo
  have right := (idle ht).accrued_mono hi
  rw [History.accrued_zero] at left
  rw [History.accrued_end _ le_rfl, (idle_data ht).2.1] at right
  exact sub_nonpos.mpr (right.trans left)

/-- For each fixed frequency the right hand side is continuous at h = 0. -/
theorem idle_shear (ht : 0 < T) {N : ℕ} (p : Direction N) (r : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (small : h < T) :
    APulso.fresh ((idle ht).editedAt (single p r) (T-h)) still =
      exp (-((HeatRay.decay N h * r)^2)/2) := by
  have e := still_coast (sub_nonneg.mpr small.le)
  have d := (single_ray p r).coast hh
  simp only [idle, History.editedAt, History.elapsed, History.events,
    if_neg (not_le.mpr (sub_pos.mpr small)), sub_zero, sub_sub_cancel,
    List.nil_append, fresh_coast_of_live _ _ e.1, e.2.1, fresh_kick, add_still,
    fresh_coast_of_live _ _ d.1, d.2.1, fresh_nil, single_G]

theorem idle_shear_limit (ht : 0 < T) {N : ℕ} (p : Direction N) (r : ℝ) :
    Filter.Tendsto (fun h => APulso.fresh ((idle ht).editedAt (single p r) (T-h)) still)
      (𝓝[≥] (0 : ℝ)) (𝓝 (APulso.fresh ((idle ht).editedAt (single p r) T) still)) := by
  let g := fun h => exp (-((HeatRay.decay N h * r)^2)/2)
  have cont : Continuous g := by unfold g HeatRay.decay; fun_prop
  have last := idle_shear ht p r le_rfl ht
  rw [sub_zero] at last
  rw [last]
  refine (cont.continuousWithinAt (x := 0) (s := Set.Ici 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with h hh hs
  exact (idle_shear ht p r hh hs).symm

def clockGap (r : ℝ) : ℝ := exp (-(r^2)/8) - exp (-(r^2)/2)

theorem clockGap_pos (hr : 0 < r) : 0 < clockGap r := by
  apply sub_pos.mpr
  rw [exp_lt_exp]
  linarith only [sq_pos_of_pos hr]

/-- Within any distance of the terminal time, rounding to that time
can incur the full error `clockGap r`. Choose one short half-life. -/
theorem clock_gap (ht : 0 < T) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ (h : ℝ) (d : State), 0 < h ∧ h < min δ T ∧ minusOne d.val = r ∧
      APulso.fresh ((idle ht).editedAt d (T-h)) still -
        APulso.fresh ((idle ht).editedAt d T) still = clockGap r := by
  obtain ⟨N, short, p, _⟩ := short_directions 1 (lt_min hδ ht)
  have pos : 0 < halfLife N := div_pos (log_pos (by norm_num))
    (sq_pos_of_pos (Nat.cast_pos.mpr (p 0).pos))
  have near : halfLife N < min δ T := by linarith only [short, pos]
  refine ⟨halfLife N, single (p 0) r, pos, near, by rw [single_size, abs_of_pos hr], ?_⟩
  have last := idle_shear ht (p 0) r le_rfl ht
  rw [sub_zero] at last
  rw [idle_shear ht (p 0) r pos.le (near.trans_le (min_le_right _ _)), last,
    halfLife_decay (p 0).pos, clockGap]
  simp only [HeatRay.decay, mul_zero, exp_zero, one_mul,
    show -((1/2*r)^2)/2 = -(r^2)/8 by ring]

end
end APulso.Modes
