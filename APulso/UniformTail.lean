import APulso.UniformClock
import APulso.CommonForce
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

theorem Arc.coast_cost (hu : Arc u (fun r => (g r).val) 0 t)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 t))
    (ht : 0 ≤ t) {φ : State → ℝ} (test : StableTest φ) :
    |arcWeight u 0 t * φ (u t) - coastValue t φ (u 0)| ≤
      3 * ∫ r in (0:ℝ)..t, minusOne (g r).val := by
  have price := hu.forced cg
  have estimate := test.coast_residual (u 0) u _ _ ht hu.regular price.continuous_price
    price.nonneg price.equation price.price
  dsimp only at estimate
  rw [sub_self, show minusOne 0 = 0 by simp [minusOne,negativeRow], mul_zero,zero_add] at estimate
  rw [abs_sub_comm]
  apply estimate.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have cont := (path_masses hu.regular (fun r _ => (u r).property.1.1)
    (fun _ _ _ => rfl)).2.1
  have cp := (pathWeight_regular ht cont).1
  apply intervalIntegral.integral_mono_on ht
    ((cp.mul price.continuous_price).intervalIntegrable_of_Icc ht)
    (price.continuous_price.intervalIntegrable_of_Icc ht)
  exact fun r hr => mul_le_of_le_one_left (minusOne_nonneg _) (arcWeight_le_one u hr.1)

theorem Arc.late_test (hu : Arc u (fun r => (g r).val) 0 t)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 t))
    (hH : 0 ≤ H) (ht : H ≤ t) {φ : State → ℝ} (test : StableTest φ) :
    |arcWeight u 0 t * φ (u t) - arcWeight u 0 H * coastValue (t-H) φ (u H)| ≤
      3 * ∫ r in H..t, minusOne (g r).val := by
  have sg : ContinuousOn (fun x => hilbert5 (g (H+x))) (Icc 0 (t-H)) := by
    refine cg.comp (continuous_const.add continuous_id).continuousOn ?_
    intro x hx
    exact ⟨add_nonneg hH hx.1, by change H+x ≤ t; linarith [hx.2]⟩
  have gap := (hu.restrict hH le_rfl).shift.coast_cost (g := fun x => g (H+x)) sg
    (sub_nonneg.mpr ht) test
  rw [shift_weight, add_zero, add_sub_cancel,
    intervalIntegral.integral_comp_add_left (fun x => minusOne (g x).val) H,
    add_zero, add_sub_cancel] at gap
  rw [← hu.weight_mul le_rfl hH ht le_rfl, mul_assoc, ← mul_sub, abs_mul,
    abs_of_pos (arcWeight_pos _ _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (arcWeight_le_one u hH)).trans gap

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
theorem extend_test_window {r s : ℝ} (hH : 0 ≤ H)
    (window : ∀ t ∈ Icc 0 H, ∀ v : ℝ → State, Arc v (fun x => (g x).val) 0 t →
      ∀ ψ : State → ℝ, StableTest ψ →
      |arcWeight v 0 t * ψ (v t) - coastValue t ψ (v 0)| ≤ r)
    (tail : ∀ t, H ≤ t → 3 * (∫ x in H..t, minusOne (g x).val) ≤ s)
    (a : State) (t : ℝ) (ht : 0 ≤ t)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 t))
    {φ : State → ℝ} (test : StableTest φ) :
    |forcedValue g 0 t φ a - coastValue t φ a| ≤ r+s := by
  refine forced_test_of_prefixes ht cg ?_ test
  intro x hx v init hv ψ stable
  rw [← init]
  rcases le_total x H with pre | post
  · have pos := tail H le_rfl
    rw [intervalIntegral.integral_same, mul_zero] at pos
    exact (window x ⟨hx.1,pre⟩ v hv ψ stable).trans (le_add_of_nonneg_right pos)
  · have late := (hv.late_test (cg.mono (Icc_subset_Icc le_rfl hx.2)) hH post stable).trans (tail x post)
    have early := window H (right_mem_Icc.mpr hH) v (hv.restrict le_rfl post)
      _ (stable.coast (x-H))
    rw [← coastValue_split ψ (v 0) hH (sub_nonneg.mpr post), add_sub_cancel] at early
    exact (abs_sub_le _ _ _).trans ((add_le_add late early).trans_eq (add_comm s r))

end
end APulso
