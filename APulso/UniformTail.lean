import APulso.UniformClock
import APulso.Observations
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Extend a common bound from a compact time interval to all dates.
The price of the forcing after the cut is paid only once. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {g u : ℝ → State} {H t : ℝ}

theorem Arc.late_cost (hu : Arc u (fun r => (g r).val) 0 t)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 t))
    (hH : 0 ≤ H) (ht : H ≤ t) :
    |arcWeight u 0 t * observable (u t) - arcWeight u 0 H * observable (u H)| ≤
      3 * ∫ r in H..t, minusOne (g r).val := by
  have price := hu.forced cg
  apply (price.increment hH ht le_rfl).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have cont := (path_masses hu.regular (fun r _ => (u r).property.1.1)
    (fun _ _ _ => rfl)).2.1
  have cp := (pathWeight_regular (hH.trans ht) cont).1
  have sub := Icc_subset_Icc hH (le_refl t)
  apply intervalIntegral.integral_mono_on ht
    (((cp.mul price.continuous_price).mono sub).intervalIntegrable_of_Icc ht)
    ((price.continuous_price.mono sub).intervalIntegrable_of_Icc ht)
  exact fun r hr => mul_le_of_le_one_left (minusOne_nonneg _) (arcWeight_le_one _ (hH.trans hr.1))

/-- A single cut works for all later observations. -/
theorem small_tail (fin : IntegrableOn (fun r => minusOne (g r).val) (Ici 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t, H ≤ t → 3 * (∫ r in H..t, minusOne (g r).val) ≤ ε := by
  let F (t : ℝ) := minusOne (g t).val
  have lim : Tendsto (fun b : ℝ => ∫ r in Ioi b, F r) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨H,hH,low⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (lim.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  refine ⟨H,hH,fun t ht => ?_⟩
  have fi : IntegrableOn F (Ioi H) := fin.mono_set (fun x hx => hH.trans (le_of_lt hx))
  have split := intervalIntegral.integral_interval_add_Ioi fi
    (fi.mono_set (Ioi_subset_Ioi ht))
  have pos : 0 ≤ ∫ r in Ioi t, F r := integral_nonneg fun _ => minusOne_nonneg _
  change 3 * (∫ r in H..t, F r) ≤ ε
  linarith only [split,pos,low]

/-- The observation time and the starting state can be chosen after
both the error bound and the cut. The price also covers failure. -/
theorem extend_window {r s : ℝ} (hH : 0 ≤ H)
    (window : ∀ t ∈ Icc 0 H, ∀ v : ℝ → State, Arc v (fun x => (g x).val) 0 t →
      |arcWeight v 0 t * observable (v t) - observable (v 0)| ≤ r)
    (tail : ∀ t, H ≤ t → 3 * (∫ x in H..t, minusOne (g x).val) ≤ s)
    (a : State) (t : ℝ) (ht : 0 ≤ t)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 t)) :
    |forcedValue g 0 t observable a - observable a| ≤ r+s := by
  apply forced_gap_of_prefixes ht cg
  intro x hx v init hv
  rw [← init]
  rcases le_total x H with pre | post
  · have pos := tail H le_rfl
    rw [intervalIntegral.integral_same, mul_zero] at pos
    exact (window x ⟨hx.1,pre⟩ v hv).trans (le_add_of_nonneg_right pos)
  · have late := (hv.late_cost (cg.mono (Icc_subset_Icc le_rfl hx.2)) hH post).trans (tail x post)
    have early := window H (right_mem_Icc.mpr hH) v (hv.restrict le_rfl post)
    exact (abs_sub_le _ _ _).trans ((add_le_add late early).trans_eq (add_comm s r))

end
end APulso
