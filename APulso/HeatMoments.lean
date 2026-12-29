import APulso.RateClasses
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Uniqueness of a vector heat sum on an open time interval.
The ordinary power series has variable exp (−t). Its center corresponds
to infinite time, so the argument requires no analyticity at release. -/

namespace APulso.HeatMoments

open Filter Set
open scoped Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def series (c : ℕ → E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)

private theorem value (c : ℕ → E) (t : ℝ) :
    (series c).sum (Real.exp (-t)) = ∑' n : ℕ, Real.exp (-(n : ℝ) * t) • c n := by
  apply tsum_congr
  intro n
  simp [series, ContinuousMultilinearMap.mkPiRing_apply, ← Real.exp_nat_mul, neg_mul]

variable [CompleteSpace E]

/-- Vanishing throughout any positive time interval determines every
rate coefficient. The left endpoint may be the release time. -/
theorem unique {c : ℕ → E} (hc : Summable c) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (zero : ∀ t ∈ Ioo a b, (∑' n : ℕ, Real.exp (-(n : ℝ) * t) • c n) = 0) :
    ∀ n, c n = 0 := by
  have radius : 1 ≤ (series c).radius := by
    have h := hc.tendsto_atTop_zero.norm.eventually
      (gt_mem_nhds (show ‖(0 : E)‖ < (1 : ℝ) by simp))
    have bound : ∀ᶠ n in atTop, ‖series c n‖ * ((1 : ℝ≥0) : ℝ)^n ≤ 1 := by
      filter_upwards [h] with n hn
      simpa [series] using le_of_lt hn
    simpa using (series c).le_radius_of_eventually_le (r := 1) 1 bound
  have analytic : AnalyticOnNhd ℝ (series c).sum (Ioo (-1) 1) := by
    intro x hx
    apply FormalMultilinearSeries.analyticOnNhd
    apply Metric.mem_eball.mpr
    refine lt_of_lt_of_le ?_ radius
    rw [← ENNReal.ofReal_one, edist_lt_ofReal, Real.dist_eq, sub_zero]
    exact abs_lt.mpr hx
  obtain ⟨z, hlo, hhi⟩ := exists_between (Real.exp_lt_exp.mpr (neg_lt_neg hab))
  have hz : z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-b)], hhi.trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))⟩
  have localZero : (series c).sum =ᶠ[𝓝 z] 0 := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
    have xpos := (Real.exp_pos _).trans hx.1
    have ht : -Real.log x ∈ Ioo a b :=
      ⟨by linarith [(Real.log_lt_iff_lt_exp xpos).mpr hx.2],
       by linarith [(Real.lt_log_iff_exp_lt xpos).mpr hx.1]⟩
    simpa only [← value, neg_neg, Real.exp_log xpos, Pi.zero_apply] using zero _ ht
  have onUnit := analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioo hz localZero
  have atOrigin : (series c).sum =ᶠ[𝓝 0] 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with x hx
    exact onUnit hx
  have trivialSeries := ((series c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le radius)).hasFPowerSeriesAt.congr atOrigin
  intro n
  simpa [series] using trivialSeries.apply_eq_zero n 1

/-- One surviving rate forces a nonzero value arbitrarily soon after release. -/
theorem exists_nonzero {c : ℕ → E} (hc : Summable c) {n : ℕ} (hn : c n ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo 0 δ, (∑' m : ℕ, Real.exp (-(m : ℝ) * t) • c m) ≠ 0 := by
  by_contra! h
  exact hn (unique hc le_rfl hδ h n)

open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot FourierProducts Diameters

/-- Apply uniqueness to the output grouped by heat rate. Every occupied
rate is an integer since the squared wave numbers are integers. -/
theorem grouped_nonzero {u : State} {k : Lattice} {ρ : ℝ} (hn : grouped u k ρ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo 0 δ, (∑' n : ℕ, Real.exp (-(n : ℝ) * t) • grouped u k n) ≠ 0 := by
  have hc : Summable (fun n : ℕ => grouped u k n) :=
    (grouped_sum u k).summable.comp_injective (Nat.cast_injective (R := ℝ))
  have someEnd : (ends k ρ).Nonempty := by
    by_contra! empty
    exact hn (by simp [grouped, empty])
  obtain ⟨q, hq⟩ := someEnd
  have rate : ↑(gap (k-q) 0 + gap q 0 : ℕ) = ρ := by
    rw [Nat.cast_add, gap_eq, gap_eq, sub_zero, sub_zero]
    exact mem_ends.mp hq
  exact exists_nonzero hc (n := gap (k-q) 0 + gap q 0) (by simpa only [rate]) hδ

end APulso.HeatMoments
