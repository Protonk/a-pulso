import APulso.CutThreshold

/-! The earlier gain and growth tests select measurable sets of
dates. Every fixed finite sum of matched rates is square integrable
up to T. Joining gives the same conclusion for the full sum. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

/-- The charge on a row is continuous before the two strict
earlier tests are imposed. Those tests describe an open set
relative to the attained dates. -/
theorem tested_rate_measurable (run : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice)
    (f : ℝ × ℝ → ℝ) (cf : Continuous f) :
    AEStronglyMeasurable (fun q =>
      if 0 < gain u r q p ∧ 0 < ‖(u q).val p‖^2 - ‖(u r).val p‖^2 then
        f (LineWork.work (u q) p, rowRate u g q p)
      else 0) (volume.restrict (Ioc r T)) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  apply AEMeasurable.aestronglyMeasurable
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
  have sub : Ioo r T ⊆ Ico s T := fun _ hq => ⟨hr.1.trans hq.1.le,hq.2⟩
  have row : Continuous (fun q : Ioo r T => (u q).val p) :=
    continuousOn_iff_continuous_domRestrict.mp ((run.lipschitz p).continuousOn.mono sub)
  have force : Continuous (fun q : Ioo r T => (g q).val p) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((OutputMass.row_cont run.force3 p).mono (sub.trans Ico_subset_Icc_self))
  have nonlin : ContinuousOn (fun q => bilinear (u q).val (u q).val p) (Ioo r T) := by
    intro q hq
    obtain ⟨b,qb,bt⟩ := exists_between hq.2
    have sq := hr.1.trans_lt hq.1
    have arc := run.arc b ⟨sq.le.trans qb.le,bt⟩
    exact ((PairDuhamel.nonlinear_cont arc p).continuousAt
      (Icc_mem_nhds sq qb)).continuousWithinAt
  have drive := continuousOn_iff_continuous_domRestrict.mp nonlin
  have work : Continuous (fun q : Ioo r T => LineWork.work (u q) p) :=
    (row.inner (𝕜 := ℝ) drive).const_mul 2
  have rate : Continuous (fun q : Ioo r T => rowRate u g q p) := by
    simp only [rowRate,vectorField,one_smul,PeriodicStability.laplacian]
    exact (row.inner (𝕜 := ℝ) (((row.const_smul (-(length p)^2 : ℝ)).add drive).add
      force)).const_mul 2
  have earlier : Continuous (fun q : Ioo r T => gain u r q p) := by
    have c := intervalIntegral.continuousOn_primitive_interval'
      (integrable run hr {p}) left_mem_uIcc
    rw [uIcc_of_le hr.2.le] at c
    exact (continuousOn_iff_continuous_domRestrict.mp
      (c.mono Ioo_subset_Icc_self)).neg.max continuous_const
  have tests : IsOpen {q : Ioo r T | 0 < gain u r q p ∧
      0 < ‖(u q).val p‖^2 - ‖(u r).val p‖^2} :=
    (isOpen_lt continuous_const earlier).inter
      (isOpen_lt continuous_const ((row.norm.pow 2).sub continuous_const))
  exact Measurable.ite tests.measurableSet
    (cf.comp (work.prodMk rate)).measurable measurable_const

theorem matched_measurable (run : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    AEStronglyMeasurable (fun q => matched u g r q p) (volume.restrict (Ioc r T)) :=
  tested_rate_measurable run hr p (fun z => max (min (-z.1) (-z.2)) 0) (by fun_prop)

/-- The arbitrary endpoint value of u has no effect on measurability. -/
theorem matchedRate_measurable (run : Run u g s T) (hr : r ∈ Ico s T) :
    AEStronglyMeasurable (matchedRate u g r) (volume.restrict (Ioc r T)) :=
  AEStronglyMeasurable.tsum (f := fun p q => matched u g r q p) (matched_measurable run hr)

theorem sq_integrable_of_bound {f G : ℝ → ℝ} (le : r ≤ T)
    (meas : AEStronglyMeasurable f (volume.restrict (Ioc r T)))
    (nn : ∀ q, 0 ≤ f q) (cont : ContinuousOn G (Icc r T))
    (bound : ∀ q ∈ Ioo r T, f q ≤ G q) :
    IntervalIntegrable (fun q => f q ^ 2) volume r T := by
  rw [← restrict_Ioo_eq_restrict_Ioc] at meas
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le le]
  have major : IntegrableOn (fun q => G q ^ 2) (Ioo r T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le le).mp ((cont.pow 2).intervalIntegrable_of_Icc le)
  refine Integrable.mono' major (meas.pow 2) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (nn q) (bound q hq) 2

/-- The joined arc supplies a continuous bound through the endpoint
for the full rate on the open interval. -/
theorem matchedRate_sq_integrable_of_join (run : Run u g s T) (hr : r ∈ Ico s T)
    (join : Joins u g s T) :
    IntervalIntegrable (fun t => matchedRate u g r t ^ 2) volume r T := by
  obtain ⟨v,agree,arc⟩ := join
  have mass := (path_masses arc.regular (fun q _ => (v q).property.1.1)
    (fun _ _ _ => rfl)).2.2
  have cont : ContinuousOn (fun q => 2 * energy (v q) * plusOne (v q).val) (Icc r T) :=
    (((RelayLate.energy_cont arc).const_mul 2).mul mass).mono (Icc_subset_Icc_left hr.1)
  refine sq_integrable_of_bound hr.2.le (matchedRate_measurable run hr)
    (fun q => tsum_nonneg (matched_nn u g r q)) cont (fun q hq => ?_)
  rw [agree (show q ∈ Ico s T from ⟨hr.1.trans hq.1.le,hq.2⟩)]
  exact matchedRate_le ..

/-- Every attained closing date gives a join for the shorter run. -/
theorem matchedRate_sq_integrable_prefix (run : Run u g s T) (hr : r ∈ Ico s T)
    {b : ℝ} (hb : b ∈ Ioo r T) :
    IntervalIntegrable (fun q => matchedRate u g r q ^ 2) volume r b := by
  have sb := hr.1.trans_lt hb.1
  have past := attained_prefix run (show b ∈ Ioo s T from ⟨sb,hb.2⟩)
  have join : Joins u g s b := ⟨u,fun _ _ => rfl,run.arc b ⟨sb.le,hb.2⟩⟩
  exact matchedRate_sq_integrable_of_join past ⟨hr.1,hb.1⟩ join

/-- For a fixed finite selection one bound per row suffices all
the way to the horizon, without a join. -/
theorem matched_sum_sq_integrable_end (run : Run u g s T) (hr : r ∈ Ico s T)
    (F : Finset Lattice) :
    IntervalIntegrable (fun q => (∑ p ∈ F, matched u g r q p)^2) volume r T := by
  let M := RelayLate.reserve (u s) g s T
  let K := ∑ p ∈ F, 2 * (Real.sqrt M * (length p * M))
  have meas := F.aestronglyMeasurable_fun_sum (f := fun p q => matched u g r q p)
    (fun p _ => matched_measurable run hr p)
  refine sq_integrable_of_bound hr.2.le meas (fun _ => Finset.sum_nonneg fun _ _ => matched_nn ..)
    (continuousOn_const (c := K)) ?_
  intro q hq
  have sq : q ∈ Ico s T := ⟨hr.1.trans hq.1.le,hq.2⟩
  refine Finset.sum_le_sum fun p _ => (matched_le ..).trans ?_
  rw [out,Finset.sum_singleton,norm_neg,LineWork.work,norm_mul,Real.norm_of_nonneg zero_le_two]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul (run.row sq p) ((Trip.nonlinear _ _).trans
      (mul_le_mul_of_nonneg_left (run.energy_le sq) (norm_nonneg _)))
      (norm_nonneg _) (Real.sqrt_nonneg _))) zero_le_two

/-- The same list can be integrated on any attained subinterval. -/
theorem matched_sum_sq_integrable (run : Run u g s T) (hr : r ∈ Ico s T)
    {t b : ℝ} (rt : r ≤ t) (tb : t ≤ b) (bt : b < T) (F : Finset Lattice) :
    IntervalIntegrable (fun q => (∑ p ∈ F, matched u g r q p)^2) volume t b := by
  refine (matched_sum_sq_integrable_end run hr F).mono_set ?_
  rw [uIcc_of_le tb,uIcc_of_le hr.2.le]
  exact Icc_subset_Icc rt bt.le

end
end APulso.CutFlow
