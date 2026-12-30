import APulso.CutRadius

/-! The heat on the outside of a radial cut is controlled by its
integrated flux in excess of the terminal gap. The initial data and
the force are paid once, with a squared radius in the denominator. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Brocot Finset Filter MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ} {n : ℕ}

private theorem annulus (h : Run u g s T) (hr : r ∈ Set.Ico s T) (hn : 0 < n)
    {F : Finset Lattice} (sub : ball n ⊆ F) :
    (∫ t in r..T, ∑ p ∈ F \ ball n, profile 1 (u t).val p ^ 2) ≤
    flux u r T n - (∑ p ∈ F, ∫ t in r..T, out (u t) {p}) +
      (slopeSize (u r) + (∫ t in r..T, energy (g t))) / (n:ℝ)^2 := by
  let w (p : Lattice) := min ((n:ℝ)^2) (length p ^ 2)
  have nn (p) : 0 ≤ w p := le_min (sq_nonneg _) (sq_nonneg _)
  have price (f : Lattice → ℝ) :
      (∑ p ∈ F \ ball n, w p * f p) = (n:ℝ)^2 * ∑ p ∈ F \ ball n, f p := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have le : (n:ℝ) ≤ length p := not_lt.mp (mt (mem_ball n p).mpr (mem_sdiff.mp hp).2)
    rw [show w p = (n:ℝ)^2 from min_eq_left (pow_le_pow_left₀ (by positivity) le _)]
  have cost := signed_weighted h hr (F \ ball n) w nn (fun _ => min_le_right _ _)
  have trace_nn : 0 ≤ ∑ p ∈ F \ ball n, w p * ‖trace u T p‖^2 :=
    sum_nonneg fun p _ => mul_nonneg (nn p) (sq_nonneg _)
  have heat := (le_add_of_nonneg_left trace_nn).trans cost
  have eq : flux u r T n = ∑ p ∈ ball n, ∫ t in r..T, out (u t) {p} := by
    have each (p) (_ : p ∈ ball n) := integrable h hr {p}
    simpa only [flux, out, sum_singleton, sum_neg_distrib] using
      intervalIntegral.integral_finsetSum each
  simp_rw [price] at heat
  rw [intervalIntegral.integral_const_mul, sum_neg_distrib, sum_sdiff_eq_sub sub] at heat
  rw [eq, ← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2)]
  linarith only [heat]

/-- Rows exactly at radius n belong to the heat tail. -/
theorem hot_bound (h : Run u g s T) (hr : r ∈ Set.Ico s T) (hn : 0 < n) :
    heatTail u r T n ≤ flux u r T n - TerminalMass.gap u g s T +
      (slopeSize (u r) + (∫ t in r..T, energy (g t))) / (n:ℝ)^2 := by
  have slope : IntervalIntegrable (fun t => slopeSize (u t)) volume r T := by
    apply h.slope_integrable.mono_set
    rw [Set.uIcc_of_le hr.2.le,Set.uIcc_of_le h.lt.le]
    exact Set.Icc_subset_Icc_left hr.1
  have all : Tendsto (fun F : Finset Lattice =>
      ∫ t in r..T, ∑ p ∈ F, profile 1 (u t).val p ^ 2) atTop
      (𝓝 (∫ t in r..T, slopeSize (u t))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => slopeSize (u t))
    · exact Eventually.of_forall fun F =>
        (heat_integrable h hr F).aestronglyMeasurable_restrict_uIoc
    · refine Eventually.of_forall fun F => ae_of_all _ fun t _ => ?_
      rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
      have a := squares (u t) 1 (by decide)
      exact (a.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq a.tsum_eq
    · exact slope
    · exact ae_of_all _ fun t _ => squares (u t) 1 (by decide)
  have d : Tendsto (fun F : Finset Lattice => ∑ p ∈ F, ∫ t in r..T, out (u t) {p})
      atTop (𝓝 (TerminalMass.gap u g s T)) := rows h hr
  unfold heatTail hot
  rw [intervalIntegral.integral_sub slope (heat_integrable h hr _)]
  refine le_of_tendsto_of_tendsto (all.sub_const _) ((d.const_sub _).add_const _) ?_
  filter_upwards [eventually_ge_atTop (ball n)] with F sub
  have a := annulus h hr hn sub
  simp_rw [sum_sdiff_eq_sub sub] at a
  rwa [intervalIntegral.integral_sub (heat_integrable h hr _) (heat_integrable h hr _)] at a

end
end APulso.CutFlow
