import APulso.LineDefect
import APulso.TerminalMass
import APulso.RelayCost

/-! A positive gap forces a loss on every sufficiently large finite
selection of rows. Fix the initial date, then the selection, before
taking the final date to the end of the attained interval. -/

namespace APulso.LineWork
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T : ℝ}

/-- Any common integrable allowance can be subtracted from the loss.
The finite set may depend on the starting date. The final date may
depend on both. -/
theorem drop (h : Run u g s T) {A : ℝ → ℝ} (ha : IntervalIntegrable A volume s T)
    {δ : ℝ} (small : δ < TerminalMass.gap u g s T) :
    ∀ᶠ r in 𝓝[<] T, ∀ᶠ F : Finset Lattice in atTop, ∀ᶠ t in 𝓝[<] T,
      δ + (∫ q in r..t, A q) <
        (∑ p ∈ F, ‖(u r).val p‖^2) - (∑ p ∈ F, ‖(u t).val p‖^2) := by
  let P (r : ℝ) := ∫ q in s..r, A q
  have prim : Tendsto P (𝓝[<] T) (𝓝 (P T)) := by
    have c := intervalIntegral.continuousOn_primitive_interval' ha left_mem_uIcc
    rw [uIcc_of_le h.lt.le] at c
    exact (c T (right_mem_Icc.mpr h.lt.le)).mono_left
      (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT h.lt))
  have part (r) (hr : r ∈ Ico s T) : IntervalIntegrable A volume s r := by
    apply ha.mono_set
    rw [uIcc_of_le hr.1, uIcc_of_le h.lt.le]
    exact Icc_subset_Icc_right hr.2.le
  have left := (prim.const_sub (P T)).const_add δ
  have right := h.energy_limit.sub_const (TerminalMass.mass (trace u T))
  filter_upwards [Ico_mem_nhdsLT h.lt,
    left.eventually_lt right (by rwa [sub_self, add_zero])] with r hr gap
  have total : Tendsto (fun F : Finset Lattice => ∑ p ∈ F, ‖(u r).val p‖^2)
      atTop (𝓝 (energy (u r))) := LineSupply.energy_sum _
  have settled : Tendsto (fun F : Finset Lattice => ∑ p ∈ F, ‖trace u T p‖^2)
      atTop (𝓝 (TerminalMass.mass (trace u T))) := LineDefect.trace_sum h
  filter_upwards [(total.sub settled).eventually (lt_mem_nhds gap)] with F enough
  have rows : Tendsto (fun t => ∑ p ∈ F, ‖(u t).val p‖^2) (𝓝[<] T)
      (𝓝 (∑ p ∈ F, ‖trace u T p‖^2)) :=
    tendsto_finsetSum F fun p _ => (h.tendsto p).norm.pow 2
  have head := rows.const_sub (∑ p ∈ F, ‖(u r).val p‖^2)
  filter_upwards [Ico_mem_nhdsLT h.lt,
    ((prim.sub_const (P r)).const_add δ).eventually_lt head enough] with t ht late
  rw [← intervalIntegral.integral_interval_sub_left (part t ht) (part r hr)]
  exact late

private theorem energy_integrable (h : Run u g s T) :
    IntervalIntegrable (fun r => energy (u r)) volume s T := by
  have c : ContinuousOn (fun r => energy (u r)) (Ioo s T) := by
    intro r hr
    obtain ⟨t,rt,ht⟩ := exists_between hr.2
    have ct := RelayLate.energy_cont (h.arc t ⟨(hr.1.trans rt).le,ht⟩)
    exact (ct.continuousAt (Icc_mem_nhds hr.1 rt)).continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.lt.le]
  have cap : IntegrableOn (fun _ => RelayLate.reserve (u s) g s T) (Ioo s T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h.lt.le).mp intervalIntegrable_const
  refine Integrable.mono' cap (c.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  rw [Real.norm_of_nonneg (energy_nn _)]
  exact h.energy_le ⟨hr.1.le,hr.2⟩

theorem allowance_integrable (h : Run u g s T) (K : ℝ) :
    IntervalIntegrable (fun q =>
      (2+K) * Brocot.slopeSize (u q) + energy (u q) + energy (g q)) volume s T :=
  ((h.slope_integrable.const_mul (2+K)).add (energy_integrable h)).add
    ((RelayCost.energy_cont h.force3).intervalIntegrable_of_Icc h.lt.le)

/-- A uniform bound for the loss of every finite selection prevents a
terminal gap. No sign restriction on K is needed. -/
theorem no_gap (h : Run u g s T) (K : ℝ)
    (loss : ∀ᶠ r in 𝓝[<] T, ∀ t ∈ Ico r T, ∀ F : Finset Lattice,
      (∑ p ∈ F, ‖(u r).val p‖^2) - (∑ p ∈ F, ‖(u t).val p‖^2) ≤
        ∫ q in r..t, ((2+K) * Brocot.slopeSize (u q) + energy (u q) + energy (g q))) :
    TerminalMass.gap u g s T = 0 := by
  refine le_antisymm (le_of_not_gt fun pos => ?_) h.gap_nonneg
  have late := drop h (allowance_integrable h K) pos
  have dates := eventually_mem_set.mpr (Ico_mem_nhdsLT h.lt)
  obtain ⟨r,hr,le,cuts⟩ := (dates.and (loss.and late)).exists
  obtain ⟨F,tail⟩ := cuts.exists
  obtain ⟨t,lt,ht⟩ := (tail.and (eventually_mem_set.mpr (Ico_mem_nhdsLT hr.2))).exists
  rw [zero_add] at lt
  exact lt.not_ge (le t ht F)

end
end APulso.LineWork
