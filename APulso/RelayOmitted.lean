import APulso.RelayMarks
import APulso.OutputMass
import APulso.RelayLate

/-! Project the forced row equation on the direction at the receiving
date. Equations (44) and (54) use different masks at each earlier date.
The integrability of their sources follows on each attained prefix. -/

namespace APulso.RelayOmitted
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot SupplyBound FourierProducts RelayMarks
open Set MeasureTheory Filter
open scoped Classical InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {f : ℝ → Coeffs} {s θ η M t b : ℝ} {k : Lattice}
  {j : ℕ} {P Q : RelayMarks.Rows}

def cheap (u : ℝ → State) (M : ℝ) (k : Lattice) (r : ℝ) :=
  M * Real.sqrt (length k * inputSquares (u r) k)

def residual (u : ℝ → State) (P Q : RelayMarks.Rows) (k : Lattice) (r : ℝ) :=
  length k * ∑' q, missing (u r) (P r) q * missing (u r) (Q r) (k-q)

private theorem missing_nn (x : State) (A : Set Lattice) (q : Lattice) :
    0 ≤ missing x A q := by
  unfold missing
  split <;> simp

theorem residual_nonneg (u : ℝ → State) (P Q : RelayMarks.Rows) (k : Lattice) (r : ℝ) :
    0 ≤ residual u P Q k r :=
  mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => mul_nonneg (missing_nn ..) (missing_nn ..))

theorem residual_le (u : ℝ → State) (P Q : RelayMarks.Rows) (k : Lattice) (r : ℝ) :
    residual u P Q k r ≤ length k * energy (u r) := by
  have h : HasSum (fun q => ‖(u r).val q‖ ^ 2) (energy (u r)) := by
    simpa [profile, energy_eq] using squares (u r) 0 (by decide)
  have H := (h.add ((Equiv.subLeft k).hasSum_iff.mpr h)).mul_left (1/2 : ℝ)
  have le (A : Set Lattice) (a : Lattice) : missing (u r) A a ≤ ‖(u r).val a‖ := by
    unfold missing
    split <;> simp
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ length k from norm_nonneg _)
  apply Real.tsum_le_of_sum_le (fun _ => mul_nonneg (missing_nn ..) (missing_nn ..))
  intro S
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) ((H.summable.sum_le_tsum S
    (fun a _ => mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans_eq
      (H.tsum_eq.trans (by ring)))
  refine (mul_le_mul (le _ _) (le _ _) (missing_nn ..) (norm_nonneg _)).trans ?_
  change _ ≤ 1/2 * (‖(u r).val a‖ ^ 2 + ‖(u r).val (k-a)‖ ^ 2)
  nlinarith only [sq_nonneg (‖(u r).val a‖ - ‖(u r).val (k-a)‖)]

theorem covered (u : ℝ → State) (P Q : RelayMarks.Rows) (k : Lattice) (r : ℝ) :
    excluded u P Q k r ≤ 2 * residual u P Q k r := by
  rw [residual, ← mul_assoc]
  exact uncovered _ _ _ _

private theorem excluded_nn (u : ℝ → State) (P Q : RelayMarks.Rows) (k : Lattice) (r : ℝ) :
    0 ≤ excluded u P Q k r :=
  tsum_nonneg fun _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _

private theorem integrate {a B : ℝ → ℝ} (ht : t ∈ Icc s b)
    (ma : Measurable (fun r : Icc s b => a r)) (cB : ContinuousOn B (Icc s b))
    (nn : ∀ r, 0 ≤ a r) (le : ∀ r, a r ≤ B r) :
    IntervalIntegrable a volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  have h : IntegrableOn a (Icc s b) := Integrable.mono'
    (cB.integrableOn_compact isCompact_Icc)
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc ma).aestronglyMeasurable
    (Eventually.of_forall fun r => by rw [Real.norm_eq_abs, abs_of_nonneg (nn r)]; exact le r)
  exact h.mono_set (Icc_subset_Icc_right ht.2)

theorem cheap_integrable (arc : Arc u f s b) (ht : t ∈ Icc s b) (M : ℝ) (k : Lattice) :
    IntervalIntegrable (cheap u M k) volume s t := by
  have ci : Measurable (fun r : Icc s b => inputSquares (u r) k) := by
    have row (a : Lattice) : Continuous (fun r : Icc s b => (u r).val a) :=
      continuousOn_iff_continuous_domRestrict.mp (OutputMass.row_cont arc.regular a)
    apply Measurable.tsum (f := fun a (r : Icc s b) =>
      profile 1 (u r).val a ^ 2 * ‖(u r).val (k-a)‖ ^ 2)
    intro a
    exact (((continuous_const.mul (row a).norm).pow 2).mul ((row (k-a)).norm.pow 2)).measurable
  apply IntervalIntegrable.const_mul
  refine integrate ht (measurable_const.mul ci).sqrt
    (((RelayLate.energy_cont arc).mul arc.slope_cont).const_mul (length k)).sqrt
    (fun _ => Real.sqrt_nonneg _) (fun r => Real.sqrt_le_sqrt ?_)
  have h := inputSquares_sum (u r)
  exact mul_le_mul_of_nonneg_left
    ((h.summable.le_tsum k (fun a _ => inputSquares_nn _ a)).trans_eq h.tsum_eq) (norm_nonneg _)

theorem missing_measurable (arc : Arc u f s b) (p : OpenDates s b P) (a : Lattice) :
    Measurable (fun r : Icc s b => missing (u r) (P r) a) := by
  have c : Continuous (fun r : Icc s b => (u r).val a) :=
    continuousOn_iff_continuous_domRestrict.mp (OutputMass.row_cont arc.regular a)
  exact Measurable.ite (p a).measurableSet measurable_const c.norm.measurable

theorem residual_integrable (arc : Arc u f s b) (ht : t ∈ Icc s b)
    (p : OpenDates s b P) (q : OpenDates s b Q) (k : Lattice) :
    IntervalIntegrable (residual u P Q k) volume s t := by
  refine integrate ht ?_ ((RelayLate.energy_cont arc).const_mul (length k))
    (residual_nonneg u P Q k) (residual_le u P Q k)
  exact measurable_const.mul (Measurable.tsum fun a =>
    (missing_measurable arc p a).mul (missing_measurable arc q (k-a)))

theorem excluded_integrable (arc : Arc u f s b) (ht : t ∈ Icc s b)
    (p : OpenDates s b P) (q : OpenDates s b Q) (k : Lattice) :
    IntervalIntegrable (excluded u P Q k) volume s t := by
  refine integrate ht ?_ (((RelayLate.energy_cont arc).const_mul (length k)).const_mul 2)
    (excluded_nn u P Q k) (fun r => (covered u P Q k r).trans (mul_le_mul_of_nonneg_left
      (residual_le u P Q k r) zero_le_two))
  apply Measurable.tsum (f := fun a (r : Icc s b) =>
    (eligible k (P r) (Q r))ᶜ.indicator (fun z => ‖incoming (u r) k z‖) a)
  intro a
  have eset : IsOpen {r : Icc s b | a ∈ eligible k (P r) (Q r)} :=
    ((p a).inter (p (k-a))).union ((q a).union (q (k-a)))
  have obs : Continuous (fun r : Icc s b => ‖incoming (u r) k a‖) :=
    continuousOn_iff_continuous_domRestrict.mp (incoming_cont arc k a).norm
  exact obs.measurable.indicator eset.measurableSet.compl

open RelayKernel (weight paid)

private theorem weight_eq (k : Lattice) (t r : ℝ) :
    weight (length k) t r = Real.exp (-(length k ^ 2) * (t-r)) := by
  unfold RelayKernel.weight
  congr 1
  ring

private theorem weight_pos (k : Lattice) (t r : ℝ) :
    0 < weight (length k) t r := Real.exp_pos _

private theorem receipt_eq (st : s ≤ t) :
    (∫ r in s..t, integrand u s η M P Q k t r) = heatReceipt u s η M P Q k t := by
  rw [intervalIntegral.integral_of_le st, ← integral_indicator measurableSet_Ioc, heatReceipt]
  congr 1
  funext r
  by_cases hr : r ∈ Ioc s t
  · exact indicator_of_mem hr _
  rw [indicator_of_notMem hr, integrand, if_neg (fun h => hr (Ioo_subset_Ioc_self h.1))]

private theorem rejected_source (hM : 0 ≤ M) (hη : 0 < η) {r : ℝ} (hr : r ∈ Ioo s t) :
    weight (length k) t r * component u k t r ≤ integrand u s η M P Q k t r +
      weight (length k) t r * (cheap u M k r + excluded u P Q k r / η) := by
  have hc : 0 ≤ cheap u M k r := mul_nonneg hM (Real.sqrt_nonneg _)
  have hx := div_nonneg (excluded_nn u P Q k r) hη.le
  rw [integrand]
  by_cases pass : Passing u η M P Q k t r
  · rw [if_pos ⟨hr,pass⟩, ← weight_eq]
    exact le_add_of_nonneg_right (mul_nonneg (weight_pos ..).le (add_nonneg hc hx))
  rw [if_neg (fun h => pass h.2), zero_add]
  apply mul_le_mul_of_nonneg_left _ (weight_pos ..).le
  rcases le_or_gt (component u k t r) (cheap u M k r) with small | large
  · exact small.trans (le_add_of_nonneg_right hx)
  refine le_trans ?_ (le_add_of_nonneg_left hc)
  rw [le_div_iff₀ hη, mul_comm]
  exact le_of_not_gt (fun loss => pass ⟨large,loss⟩)

private theorem known_integrable (arc : Arc u (fun r => (g r).val) s b)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s b)) (ht : t ∈ Icc s b)
    (M : ℝ) (k : Lattice) :
    IntervalIntegrable (fun r => ‖(g r).val k‖ + cheap u M k r) volume s t :=
  (((OutputMass.row_cont cg k).norm.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
    ht.1).add (cheap_integrable arc ht M k)

/-- Equation (44) for the actual signed projection. Failure includes
an empty receiving row. The comparison also holds when t = s. -/
theorem failed (arc : Arc u (fun r => (g r).val) s b)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s b)) (ht : t ∈ Icc s b)
    (p : OpenDates s b P) (q : OpenDates s b Q) (hM : 0 ≤ M) (hη : 0 < η)
    (fail : ¬ (0 < ‖(u t).val k‖ ∧
      θ * ‖(u t).val k‖ < heatReceipt u s η M P Q k t)) :
    (1-θ) * ‖(u t).val k‖ ≤ weight (length k) t s * ‖(u s).val k‖ +
      paid s t (length k) (fun r => ‖(g r).val k‖ + cheap u M k r + excluded u P Q k r / η) := by
  by_cases occ : 0 < ‖(u t).val k‖
  · have hk : k ≠ 0 := by
      rintro rfl
      simp [(u t).property.1.1] at occ
    let e := direction (u t) k
    let L : CVec →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ e).restrictScalars ℝ)
    have le (z : CVec) : L z ≤ ‖z‖ :=
      (Complex.re_le_norm (inner ℂ e z)).trans ((norm_inner_le_norm ..).trans
        (mul_le_of_le_one_left (norm_nonneg _) (direction_norm _ _ occ).le))
    have same : L ((u t).val k) = ‖(u t).val k‖ := by
      change (inner ℂ (direction (u t) k) ((u t).val k)).re = _
      rw [direction, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
        Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
        pow_two, ← mul_assoc, inv_mul_cancel₀ occ.ne', one_mul]
    let D (r : ℝ) := weight (length k) t r • (PairDuhamel.nonlinear u r k + (g r).val k)
    have w := RelayKernel.continuous (length k) t
    have cD : ContinuousOn D (Icc s t) :=
      (w.continuousOn.fun_smul ((PairDuhamel.nonlinear_cont arc k).add
        (OutputMass.row_cont cg k))).mono (Icc_subset_Icc_right ht.2)
    have row := OutputMass.row arc cg ht k
    simp only [OutputMass.rate, max_eq_right (one_le_pow₀ (frequency_gap hk) (n := 2)),
      ← weight_eq] at row
    change (u t).val k = weight (length k) t s • (u s).val k + ∫ r in s..t, D r at row
    have proj := congrArg L row
    rw [same, map_add, map_smul, smul_eq_mul,
      ← L.intervalIntegral_comp_comm (cD.intervalIntegrable_of_Icc ht.1)] at proj
    have iD : IntervalIntegrable (fun r => L (D r)) volume s t :=
      (L.continuous.comp_continuousOn cD).intervalIntegrable_of_Icc ht.1
    have ih := (RelayMarks.integrable arc p q η M k ht).intervalIntegrable (a := s) (b := t)
    have ib := ((known_integrable arc cg ht M k).add
      ((excluded_integrable arc ht p q k).div_const η)).continuousOn_mul w.continuousOn
    have est := intervalIntegral.integral_mono_on_of_le_Ioo ht.1 iD (ih.add ib) (by
      intro r hr
      change L (weight (length k) t r • (PairDuhamel.nonlinear u r k + (g r).val k)) ≤ _
      rw [map_smul, smul_eq_mul, map_add, mul_add]
      have h := rejected_source (u := u) (k := k) (P := P) (Q := Q) hM hη hr
      change _ * L (PairDuhamel.nonlinear u r k) ≤ _ at h
      exact (add_le_add h (mul_le_mul_of_nonneg_left (le ((g r).val k))
        (weight_pos k t r).le)).trans_eq (by ring))
    rw [intervalIntegral.integral_add ih ib, receipt_eq ht.1] at est
    simp only [paid]
    have left := mul_le_mul_of_nonneg_left (le ((u s).val k)) (weight_pos k t s).le
    have cap := le_of_not_gt (fun h => fail ⟨occ,h⟩)
    linarith only [proj, est, left, cap]
  have z := le_antisymm (le_of_not_gt occ) (norm_nonneg _)
  rw [z, mul_zero]
  refine add_nonneg (mul_nonneg (weight_pos ..).le (norm_nonneg _))
    (intervalIntegral.integral_nonneg ht.1 fun r _ => mul_nonneg (weight_pos ..).le ?_)
  exact add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg _)))
    (div_nonneg (excluded_nn ..) hη.le)

/-- The two orientations of uncovered inputs cost one copy each of
the convolution. This estimate has no division by the receiving threshold. -/
theorem failed_convolution (arc : Arc u (fun r => (g r).val) s b)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s b)) (ht : t ∈ Icc s b)
    (p : OpenDates s b P) (q : OpenDates s b Q) (hM : 0 ≤ M) (hη : 0 < η)
    (fail : ¬ (0 < ‖(u t).val k‖ ∧
      θ * ‖(u t).val k‖ < heatReceipt u s η M P Q k t)) :
    (1-θ) * ‖(u t).val k‖ ≤
      (weight (length k) t s * ‖(u s).val k‖ +
        paid s t (length k) (fun r => ‖(g r).val k‖ + cheap u M k r)) +
        (2 / η) * paid s t (length k) (residual u P Q k) := by
  have w := (RelayKernel.continuous (length k) t).continuousOn (s := uIcc s t)
  have a := known_integrable arc cg ht M k
  have i := (a.add ((excluded_integrable arc ht p q k).div_const η)).continuousOn_mul w
  have j := (a.continuousOn_mul w)
  have l := ((residual_integrable arc ht p q k).continuousOn_mul w).const_mul (2 / η)
  refine (failed arc cg ht p q hM hη fail).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  unfold paid
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add j l]
  refine intervalIntegral.integral_mono_on ht.1 i (j.add l) fun r _ => ?_
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (covered u P Q k r) hη.le) (weight_pos k t r).le
  simp only [mul_add]
  exact add_le_add le_rfl (h.trans_eq (by ring))

/-- The omissions at stage j and depth d+1. -/
def h (u : ℝ → State) (s θ η M : ℝ) (d j : ℕ) (r : ℝ) (k : Lattice) :=
  missing (u r) (stage u s θ η M (marked u s θ η M d) j r) k

def free (u g : ℝ → State) (s θ M t : ℝ) (k : Lattice) :=
  (1-θ)⁻¹ * (weight (length k) t s * ‖(u s).val k‖ +
    paid s t (length k) (fun r => ‖(g r).val k‖ + cheap u M k r))

/-- The previous depth is fixed. The second input is the array passed
from stage to stage in (54). -/
def K (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (y : ℝ → Lattice → ℝ) (t : ℝ) (k : Lattice) :=
  2 / (η * (1-θ)) * paid s t (length k) (fun r =>
    length k * ∑' a, missing (u r) (marked u s θ η M d r) a * y r (k-a))

theorem start (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (r : ℝ) (k : Lattice) :
    h u s θ η M d 0 r k = ‖(u r).val k‖ := by
  simp [h, stage, missing]

theorem stop (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (r : ℝ) (k : Lattice)
    (late : RelayRank.cap (length k) ≤ j) :
    h u s θ η M d j r k = missing (u r) (marked u s θ η M (d+1) r) k := by
  have same := stage_min u s θ η M (marked u s θ η M d) j r k
  rw [min_eq_right late] at same
  by_cases mem : k ∈ stage u s θ η M (marked u s θ η M d) (RelayRank.cap (length k)) r <;>
    simp [h, missing, same, marked, mem]

/-- Equation (54) holds exactly over the active ranks, including for
rows already marked at the next stage where the left side vanishes. -/
theorem step (arc : Arc u (fun r => (g r).val) s b)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s b)) (ht : t ∈ Icc s b)
    (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η) (d : ℕ) (active : j < RelayRank.cap (length k)) :
    h u s θ η M d (j+1) t k ≤ free u g s θ M t k +
      K u s θ η M d (h u s θ η M d j) t k := by
  let A := marked u s θ η M d
  let B := stage u s θ η M A j
  have p := marked_open arc hM θ η d
  have q := stage_open arc hM p θ η j
  have pos := sub_pos.mpr hθ
  change missing (u t) (stage u s θ η M A (j+1) t) k ≤
    (1-θ)⁻¹ * _ + 2 / (η * (1-θ)) * paid s t (length k) (residual u A B k)
  rw [missing]
  split
  · refine add_nonneg (mul_nonneg (inv_nonneg.mpr pos.le) (add_nonneg
      (mul_nonneg (weight_pos ..).le (norm_nonneg _)) ?_))
      (mul_nonneg (by positivity) ?_)
    · exact intervalIntegral.integral_nonneg ht.1 fun _ _ =>
        mul_nonneg (weight_pos ..).le (add_nonneg (norm_nonneg _)
          (mul_nonneg hM (Real.sqrt_nonneg _)))
    · exact intervalIntegral.integral_nonneg ht.1 fun _ _ =>
        mul_nonneg (weight_pos ..).le (residual_nonneg ..)
  · rename_i no
    have bound := failed_convolution arc cg ht p q hM hη
      (mt (stage_step active).mpr no)
    apply (mul_le_mul_iff_right₀ pos).mp
    exact bound.trans_eq (by field_simp; rfl)

end
end APulso.RelayOmitted
