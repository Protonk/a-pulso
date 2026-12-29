import APulso.RelayOutside
import APulso.RelaySurplus
import APulso.OutputMass
import APulso.ForcedSlope

/-! Integrability of the actual moving masks in (50). All measurability
statements are relative to the attained interval. We dominate the omitted
and selected sums by continuous quantities on the full motion. -/

namespace APulso.RelayCost
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot Set Filter MeasureTheory
open RelayRoots RelayMarks RelayFirst SupplyBound SupplyConvolution
open scoped Classical InnerProductSpace
noncomputable section

variable {s b M : ℝ} {u g : ℝ → State} {f : ℝ → Coeffs} {P : RelayMarks.Rows}

theorem energy_cont (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s b)) :
    ContinuousOn (fun r => energy (g r)) (Icc s b) := by
  have eq (x : State) : ‖lowerOperator 3 (hilbert3 x)‖ ^ 2 = energy x :=
    congrArg (· ^ 2) (PeriodicL2.unweight_norm x.property.1.1 (fun _ => rfl))
  exact (((lowerOperator 3).continuous.comp_continuousOn cg).norm.pow 2).congr
    (fun _ _ => (eq _).symm)

private theorem dominated (sb : s ≤ b) {F G : ℝ → ℝ}
    (m : Measurable (fun r : Icc s b => F r)) (c : ContinuousOn G (Icc s b))
    (le : ∀ r, ‖F r‖ ≤ G r) : IntervalIntegrable F volume s b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le sb,
    integrableOn_iff_comap_subtypeVal measurableSet_Icc]
  have hi : IntegrableOn G (Icc s b) := c.integrableOn_compact isCompact_Icc
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Icc] at hi
  exact hi.mono' m.aestronglyMeasurable (Eventually.of_forall fun r => le r)

private theorem row (arc : Arc u f s b) (k : Lattice) :
    Continuous (fun r : Icc s b => (u r).val k) :=
  continuousOn_iff_continuous_domRestrict.mp (OutputMass.row_cont arc.regular k)

private theorem missing_measurable (arc : Arc u f s b) (p : OpenDates s b P) (k : Lattice) :
    Measurable (fun r : Icc s b => missing (u r) (P r) k) :=
  Measurable.ite (p k).measurableSet measurable_const (row arc k).norm.measurable

theorem Zout_le (x : State) (A : Set Lattice) : Zout x A ≤ Z x := by
  refine hasSum_le ?_ (Zout_sum x A) (Z_sum x)
  intro k
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  unfold missing
  split <;> simp

theorem Zout_integrable (arc : Arc u f s b) (sb : s ≤ b) (hM : 0 ≤ M)
    (θ η : ℝ) (d : ℕ) :
    IntervalIntegrable (fun r => Zout (u r) (marked u s θ η M d r)) volume s b := by
  refine dominated sb ?_ (RelayOpen.Z_cont arc) ?_
  · apply Measurable.tsum (f := fun k (r : Icc s b) =>
      length k ^ 3 * missing (u r) (marked u s θ η M d r) k ^ 2)
    intro k
    exact measurable_const.mul ((missing_measurable arc (marked_open arc hM θ η d) k).pow_const 2)
  · intro r
    rw [Real.norm_of_nonneg (Zout_nn ..)]
    exact Zout_le _ _

theorem rest_integrable (arc : Arc u f s b) (sb : s ≤ b) (hM : 0 ≤ M)
    (θ η : ℝ) (d : ℕ) :
    IntervalIntegrable (fun r => rest (u r) (marked u s θ η M d r) ^ 2) volume s b := by
  refine dominated sb ?_ (arc.slope_cont.pow 2) ?_
  · apply Measurable.pow_const
    apply Measurable.tsum (f := fun k (r : Icc s b) =>
      (length k * missing (u r) (marked u s θ η M d r) k) ^ 2)
    intro k
    exact (measurable_const.mul (missing_measurable arc (marked_open arc hM θ η d) k)).pow_const 2
  · intro r
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (tsum_nonneg fun _ => sq_nonneg _) (rest_le ..) 2

private theorem along_cont (arc : Arc u f s b) (k : Lattice) :
    Continuous (fun r : Icc s b => along ((u r).val k) (bilinear (u r).val (u r).val k)) :=
  Complex.continuous_re.comp
    ((row arc k).inner (𝕜 := ℂ)
      (continuousOn_iff_continuous_domRestrict.mp (PairDuhamel.nonlinear_cont arc k)))

/-- In the test at the current date the direction also moves. The
product formula works even at an empty row, where its inverse norm
in Lean is zero. -/
private theorem component_measurable (arc : Arc u f s b) (k : Lattice) :
    Measurable (fun r : Icc s b => component u k r r) := by
  have eq (r : Icc s b) : component u k r r =
      ‖(u r).val k‖⁻¹ * along ((u r).val k) (bilinear (u r).val (u r).val k) := by
    rw [component, direction, along, along, ← Complex.coe_smul, inner_smul_left,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
  simp_rw [eq]
  exact (row arc k).norm.measurable.inv.mul (along_cont arc k).measurable

private theorem passing (arc : Arc u f s b) (p : OpenDates s b P) (η M : ℝ) (k : Lattice) :
    MeasurableSet {r : Icc s b | Passing u η M P (fun _ => ∅) k r r} := by
  have ci : Measurable (fun r : Icc s b => inputSquares (u r) k) := by
    apply Measurable.tsum (f := fun a (r : Icc s b) =>
      profile 1 (u r).val a ^ 2 * ‖(u r).val (k-a)‖ ^ 2)
    intro a
    exact (((continuous_const.mul (row arc a).norm).pow 2).mul
      ((row arc (k-a)).norm.pow 2)).measurable
  have ce : Measurable (fun r : Icc s b => excluded u P (fun _ => ∅) k r) := by
    apply Measurable.tsum (f := fun a (r : Icc s b) =>
      (eligible k (P r) ∅)ᶜ.indicator (fun z => ‖incoming (u r) k z‖) a)
    intro a
    have eset : IsOpen {r : Icc s b | a ∈ eligible k (P r) ∅} := by
      simpa only [eligible, mem_ofPred_eq, notMem_empty, or_self, or_false] using!
        (p a).inter (p (k-a))
    have obs : Continuous (fun r : Icc s b => ‖incoming (u r) k a‖) :=
      continuousOn_iff_continuous_domRestrict.mp (FourierProducts.incoming_cont arc k a).norm
    exact obs.measurable.indicator eset.measurableSet.compl
  have cb := component_measurable arc k
  exact (measurableSet_lt (measurable_const.mul (measurable_const.mul ci).sqrt) cb).inter
    (measurableSet_lt ce (measurable_const.mul cb))

theorem production_measurable (arc : Arc u f s b) (hM : 0 ≤ M)
    (θ η : ℝ) (d : ℕ) :
    Measurable (fun r : Icc s b => RelaySurplus.production u s θ η M d r) := by
  have op := marked_open arc hM θ η d
  apply Measurable.tsum (f := fun k (r : Icc s b) =>
    (RelaySurplus.rows u s θ η M d r).indicator (SupplyRoots.production (u r)) k)
  intro k
  have ms : MeasurableSet {r : Icc s b | k ∈ RelaySurplus.rows u s θ η M d r} :=
    (op k).measurableSet.inter (passing arc op η M k)
  exact (measurable_const.mul (along_cont arc k).measurable).indicator ms

/-- The finite production estimate is uniform in the choice of rows. -/
theorem selected_bound (v : State) (A : Set Lattice) :
    (∑' k, A.indicator (SupplyRoots.production v) k) ^ 2 ≤
      312 * Z v * slopeSize v ^ 2 := by
  refine le_of_tendsto (((production_sum v).indicator A).hasSum.pow 2)
    (Eventually.of_forall fun S => ?_)
  simpa only [Finset.sum_filter, Set.indicator] using
    RelayInputs.production_sq v (S.filter (· ∈ A))

theorem critical_integrable (arc : Arc u f s b) (sb : s ≤ b) (hM : 0 ≤ M)
    (θ η : ℝ) (d : ℕ) (β : ℝ) :
    IntervalIntegrable (RelaySurplus.critical u s θ η M d β) volume s b := by
  have cz := RelayOpen.Z_cont arc
  have cx := RelayOpen.X_cont arc
  have c : ContinuousOn (fun r => Real.sqrt (312 * Z (u r) * slopeSize (u r) ^ 2) +
      |β| * Z (u r)) (Icc s b) :=
    ((continuousOn_const.mul cz).mul (arc.slope_cont.pow 2)).sqrt.add (continuousOn_const.mul cz)
  refine dominated sb ?_ c ?_
  · have mz := (continuousOn_iff_continuous_domRestrict.mp cz).measurable
    have mx := (continuousOn_iff_continuous_domRestrict.mp cx).measurable
    exact (((production_measurable arc hM θ η d).sub (measurable_const.mul mz)).max
      measurable_const).div (measurable_const.add mx)
  · intro r
    have den : 1 ≤ 1 + X (u r) := le_add_of_nonneg_right (X_nn _)
    have nz := Z_nn (u r)
    unfold RelaySurplus.critical
    have nn := le_max_right (RelaySurplus.production u s θ η M d r - β * Z (u r)) 0
    rw [Real.norm_of_nonneg (div_nonneg nn (zero_le_one.trans den))]
    refine (div_le_self nn den).trans (max_le ?_ ?_)
    · rw [sub_eq_add_neg, ← neg_mul]
      exact add_le_add (Real.le_sqrt_of_sq_le (selected_bound _ _))
        (mul_le_mul_of_nonneg_right (neg_le_abs β) nz)
    · exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) nz)

end
end APulso.RelayCost
