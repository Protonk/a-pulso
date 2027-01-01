import APulso.CutMatchedMeasure

/-! The sum of the individual squared matched rates is bounded by
the squared energy times the dissipation rate, with a factor four.
Its integral is therefore uniformly bounded even on a missed run. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot TerminalRows Set Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

/-- The output frequency from the nonlinear term supplies just
the weight in the squared slope after squaring the row rate. -/
theorem diagonal_le (u g : ℝ → State) (r q : ℝ) (F : Finset Lattice) :
    (∑ p ∈ F, (matched u g r q p)^2) ≤ 4 * energy (u q)^2 * slopeSize (u q) := by
  have h := squares (u q) 1 (by decide)
  have part := (h.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left part
    (by positivity : 0 ≤ 4 * energy (u q)^2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have work := matched_le u g r q p
  rw [out,Finset.sum_singleton,norm_neg,LineWork.work,norm_mul,Real.norm_of_nonneg zero_le_two]
    at work
  have cap := work.trans (mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (Trip.nonlinear _ _) (norm_nonneg _))) zero_le_two)
  exact (pow_le_pow_left₀ (matched_nn ..) cap 2).trans_eq (by rw [profile,pow_one]; ring)

/-- Integrate each squared rate on the same interval. -/
theorem diagonal_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice)
    {t b : ℝ} (rt : r ≤ t) (hb : b ∈ Ioo t T) :
    IntervalIntegrable (fun q => ∑ p ∈ F, (matched u g r q p)^2) volume t b := by
  let f (p : Lattice) (q : ℝ) := (matched u g r q p)^2
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume t b := by
    simpa only [Finset.sum_singleton] using
      matched_sum_sq_integrable run hr rt hb.1.le hb.2 {p}
  change IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume t b
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each

/-- Even the full sum of the individual squares is integrable up
to T, since energy stays bounded and total dissipation is finite. -/
theorem diagonal_series_integrable (run : Run u g s T) (hr : r ∈ Ico s T) :
    IntervalIntegrable (fun q => ∑' p, (matched u g r q p)^2) volume r T := by
  have meas : AEStronglyMeasurable (fun q => ∑' p, (matched u g r q p)^2)
      (volume.restrict (Ioc r T)) :=
    AEStronglyMeasurable.tsum (f := fun p q => (matched u g r q p)^2)
      (fun p => (matched_measurable run hr p).pow 2)
  let K := 4 * RelayLate.reserve (u s) g s T ^ 2
  have part : IntervalIntegrable (fun q => K * slopeSize (u q)) volume r T := by
    refine (run.slope_integrable.const_mul K).mono_set ?_
    rw [uIcc_of_le hr.2.le,uIcc_of_le run.lt.le]
    exact Icc_subset_Icc_left hr.1
  rw [← restrict_Ioo_eq_restrict_Ioc] at meas
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.2.le] at part ⊢
  refine Integrable.mono' part meas ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)]
  have sq : q ∈ Ico s T := ⟨hr.1.trans hq.1.le,hq.2⟩
  refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (fun F => (diagonal_le u g r q F).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (energy_nn _) (run.energy_le sq) 2)
      (by norm_num)) (sq_nonneg _)

/-- Even a list chosen within the interval costs at most the
integral of the whole series from the left endpoint onward. -/
theorem diagonal_interval_le (run : Run u g s T) (hr : r ∈ Ico s T)
    {t b : ℝ} (rt : r ≤ t) (hb : b ∈ Ioo t T) (F : Finset Lattice) :
    (∫ q in t..b, ∑ p ∈ F, (matched u g r q p)^2) ≤
      ∫ q in t..T, ∑' p, (matched u g r q p)^2 := by
  let total (q : ℝ) := ∑' p, (matched u g r q p)^2
  have lt := hb.1.trans hb.2
  have part : IntervalIntegrable total volume t T := by
    refine (diagonal_series_integrable run hr).mono_set ?_
    rw [uIcc_of_le lt.le,uIcc_of_le hr.2.le]
    exact Icc_subset_Icc_left rt
  have both : IntervalIntegrable total volume t b := by
    refine part.mono_set ?_
    rw [uIcc_of_le hb.1.le,uIcc_of_le lt.le]
    exact Icc_subset_Icc_right hb.2.le
  refine le_trans (intervalIntegral.integral_mono_on hb.1.le
    (diagonal_integrable run hr F rt hb) both ?_)
    (intervalIntegral.integral_mono_interval le_rfl hb.1.le hb.2.le
      (Eventually.of_forall fun _ => tsum_nonneg fun _ => sq_nonneg _) part)
  intro q _
  exact (summable_of_sum_le (fun _ => sq_nonneg _) (diagonal_le u g r q)).sum_le_tsum F
    (fun _ _ => sq_nonneg _)

/-- The same bound works for every finite list and attained
closing date. No joining hypothesis is needed. -/
theorem diagonal_bound (run : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ D : ℝ, ∀ F : Finset Lattice, ∀ b ∈ Ioo r T,
      (∫ q in r..b, ∑ p ∈ F, (matched u g r q p)^2) ≤ D :=
  ⟨∫ q in r..T, ∑' p, (matched u g r q p)^2, fun F _ hb =>
    diagonal_interval_le run hr le_rfl hb F⟩

end
end APulso.CutFlow
