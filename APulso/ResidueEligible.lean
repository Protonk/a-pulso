import APulso.RelayMarks
import APulso.RelayLate

/-! Select earlier contributions to a receipt using the direction at
the receiving date. The positivity test is on the sum of both orders.
Keep both when it passes, including when one order has negative sign. -/

namespace APulso.ResidueEligible
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot SupplyBound FourierProducts RelayMarks RelaySource
open RelayMotion (Mask interior received)
open Set MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section

/-- The last active test in the receipt for depth d+1. Both earlier
sets are evaluated on the original motion. Depth zero has no receipt. -/
def mask (u : ℝ → State) (s θ η M : ℝ) (depth : ℕ) (t : ℝ) : Mask :=
  match depth with
  | 0 => fun _ _ => ∅
  | d+1 => fun r k =>
    let P := marked u s θ η M d
    let Q := stage u s θ η M P (RelayRank.cap (length k) - 1)
    {q | r ∈ Ioo s t ∧ Passing u η M P Q k t r ∧ q ∈ eligible k (P r) (Q r) ∧
      0 < along (direction (u t) k) (combined (u r) (k-q) q)}

variable {u : ℝ → State} {f : ℝ → Coeffs} {s θ η M t r : ℝ} {k q : Lattice} {depth : ℕ}

theorem reverse (h : q ∈ mask u s θ η M depth t r k) :
    k-q ∈ mask u s θ η M depth t r k := by
  cases depth with
  | zero => exact False.elim h
  | succ d =>
    simp only [mask, mem_ofPred_eq] at h ⊢
    refine ⟨h.1, h.2.1, SupplyLabels.eligible_swap _ _ _ _ h.2.2.1, ?_⟩
    have eq : combined (u r) (k-(k-q)) (k-q) = combined (u r) (k-q) q := by
      simp only [combined, sub_sub_cancel, add_comm q (k-q), sub_add_cancel]
      exact add_comm _ _
    rw [eq]
    exact h.2.2.2

/-- Each order has measurable dates of membership. The outer restriction
is written explicitly to match the selection used in heat estimates. -/
theorem measurable (arc : Arc u f s t) (hM : 0 ≤ M) (θ η : ℝ) (depth : ℕ) :
    ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ mask u s θ η M depth t r k} := by
  intro k q
  cases depth with
  | zero => simp [mask]
  | succ d =>
    let P := marked u s θ η M d
    let Q := stage u s θ η M P (RelayRank.cap (length k) - 1)
    have p : OpenDates s t P := marked_open arc hM θ η d
    have a : OpenDates s t Q := stage_open arc hM p θ η _
    have good : IsOpen {r : Icc s t | q ∈ eligible k (P r) (Q r)} :=
      ((p q).inter (p (k-q))).union ((a q).union (a (k-q)))
    have pair : ContinuousOn (fun r => combined (u r) (k-q) q) (Icc s t) := by
      simp only [combined, sub_add_cancel]
      exact (incoming_cont arc k q).add (incoming_cont arc k (k-q))
    have proj : Continuous (fun r : Icc s t =>
        along (direction (u t) k) (combined (u r) (k-q) q)) :=
      Complex.continuous_re.comp (continuous_const.inner (𝕜 := ℂ)
        (continuousOn_iff_continuous_domRestrict.mp pair))
    let A := {r | r ∈ Ioo s t ∧ q ∈ mask u s θ η M (d+1) t r k}
    have sub : A ⊆ Icc s t := fun _ h => Ioo_subset_Icc_self h.1
    have inside : MeasurableSet ((Subtype.val : Icc s t → ℝ) ⁻¹' A) :=
      (measurable_subtype_coe measurableSet_Ioo).inter
        ((measurable_subtype_coe measurableSet_Ioo).inter
          ((pass_measurable arc p a η M k t).inter
            (good.measurableSet.inter (isOpen_lt continuous_const proj).measurableSet)))
    have h := (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr inside
    rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_self_of_subset_left sub] at h

/-- A measurable selection has an integrable absolute source at each
fixed output, regardless of the number of selected orders there. -/
theorem source_integrable {S : Mask} (arc : Arc u f s t) (st : s ≤ t)
    (meas : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k}) (k : Lattice) :
    IntervalIntegrable (fun r => d (u r) (interior S s t r) k) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le st]
  refine Integrable.mono_nonneg
    (((RelayLate.energy_cont arc).const_mul (length k)).integrableOn_compact isCompact_Icc)
    (d_measurable (S := interior S s t) arc meas k)
    (Filter.Eventually.of_forall fun _ => d_nonneg ..) (Filter.Eventually.of_forall fun r => ?_)
  have z : HasSum (fun p => ‖(u r).val p‖^2) (energy (u r)) := by
    simpa [profile, energy_eq] using squares (u r) 0 (by decide)
  have a := (z.add ((Equiv.subLeft k).hasSum_iff.mpr z)).mul_left (length k/2)
  refine (hasSum_le ?_ (d_sum (u r) (interior S s t r) k) a).trans_eq (by ring)
  intro q
  have le : (interior S s t r k).indicator (fun p => ‖incoming (u r) k p‖) q ≤
      ‖incoming (u r) k q‖ := by
    rw [indicator_apply]; split <;> simp
  refine (le.trans (ReturnQuota.at_output ..)).trans ?_
  change _ ≤ length k/2 * (‖(u r).val q‖^2 + ‖(u r).val (k-q)‖^2)
  nlinarith only [mul_nonneg (show 0 ≤ length k from norm_nonneg _)
    (sq_nonneg (‖(u r).val q‖ - ‖(u r).val (k-q)‖))]

/-- It suffices to cover both orders of each pair with strictly
positive combined component on a symmetric set. -/
theorem covered (x : State) {e : CVec} (he : ‖e‖ ≤ 1)
    (G : Set Lattice) (A : Lattice → Set Lattice)
    (symm : ∀ q ∈ G, k-q ∈ G)
    (keep : ∀ q ∈ G, 0 < along e (combined x (k-q) q) → q ∈ A k ∧ k-q ∈ A k) :
    along e (SupplyLabels.total x k G) ≤ d x A k := by
  let P : CVec →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ e).restrictScalars ℝ)
  have le (z : CVec) : P z ≤ ‖z‖ :=
    (Complex.re_le_norm (inner ℂ e z)).trans ((norm_inner_le_norm ..).trans
      (mul_le_of_le_one_left (norm_nonneg _) he))
  have left := ((incoming_sum x k).summable.indicator G).hasSum
  have right := d_sum x A k
  have bound : P (SupplyLabels.total x k G + SupplyLabels.total x k G) ≤ d x A k + d x A k := by
    refine hasSum_le ?_ (P.hasSum (left.add ((Equiv.subLeft k).hasSum_iff.mpr left)))
      (right.add ((Equiv.subLeft k).hasSum_iff.mpr right))
    intro q
    change P (G.indicator (incoming x k) q + G.indicator (incoming x k) (k-q)) ≤
      (A k).indicator (fun p => ‖incoming x k p‖) q +
      (A k).indicator (fun p => ‖incoming x k p‖) (k-q)
    have nn (p) := indicator_nonneg (s := A k) (fun p _ => norm_nonneg (incoming x k p)) p
    by_cases hq : q ∈ G
    · rw [indicator_of_mem hq, indicator_of_mem (symm q hq)]
      by_cases pos : 0 < along e (combined x (k-q) q)
      · obtain ⟨a,b⟩ := keep q hq pos
        rw [indicator_of_mem a, indicator_of_mem b, map_add]
        exact add_le_add (le _) (le _)
      rw [combined, sub_add_cancel] at pos
      exact (le_of_not_gt pos).trans (add_nonneg (nn _) (nn _))
    have no : k-q ∉ G := fun h => hq (sub_sub_cancel k q ▸ symm _ h)
    rw [indicator_of_notMem hq, indicator_of_notMem no, add_zero, map_zero]
    exact add_nonneg (nn _) (nn _)
  rw [map_add] at bound
  change P (SupplyLabels.total x k G) ≤ d x A k
  linarith only [bound]

/-- The receipt integrand is zero at the two endpoints and off the interval. -/
theorem heatReceipt_eq {P Q : RelayMarks.Rows} (st : s ≤ t) :
    heatReceipt u s η M P Q k t = ∫ r in s..t, integrand u s η M P Q k t r := by
  rw [intervalIntegral.integral_of_le st, ← integral_indicator measurableSet_Ioc, heatReceipt]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  by_cases hr : r ∈ Ioc s t
  · exact (indicator_of_mem hr _).symm
  rw [indicator_of_notMem hr, integrand, if_neg (fun h => hr (Ioo_subset_Ioc_self h.1))]

/-- The same mask supplies every marked row. Test the combined
component against the receiving direction, then integrate the
absolute lengths of both orders against the original heat kernel. -/
theorem retained (arc : Arc u f s t) (st : s ≤ t) (hM : 0 ≤ M)
    (mem : k ∈ marked u s θ η M depth t) :
    (1-η) * receipt u s θ η M depth t k ≤ received u (mask u s θ η M depth t) s t k := by
  cases depth with
  | zero =>
    rw [receipt, mul_zero]
    exact intervalIntegral.integral_nonneg st fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (d_nonneg ..)
  | succ j =>
    let P := marked u s θ η M j
    let Q := stage u s θ η M P (RelayRank.cap (length k) - 1)
    let S := mask u s θ η M (j+1) t
    have po : OpenDates s t P := marked_open arc hM θ η j
    have qo : OpenDates s t Q := stage_open arc hM po θ η _
    have eq : receipt u s θ η M (j+1) t k = ∫ r in s..t, integrand u s η M P Q k t r :=
      ResidueEligible.heatReceipt_eq st
    rw [eq, ← intervalIntegral.integral_const_mul, received, RelayKernel.paid]
    have ia := (RelayMarks.integrable arc po qo η M k ⟨st,le_rfl⟩).intervalIntegrable
      (a := s) (b := t)
    have ib := source_integrable arc st (measurable arc hM θ η (j+1)) k
    apply intervalIntegral.integral_mono_on_of_le_Ioo st (ia.const_mul _)
      (ib.continuousOn_mul (RelayKernel.continuous (length k) t).continuousOn)
    intro r hr
    rw [integrand]
    by_cases pass : Passing u η M P Q k t r
    · rw [if_pos ⟨hr,pass⟩, mul_left_comm, show Real.exp (-(length k^2) * (t-r)) =
        RelayKernel.weight (length k) t r by unfold RelayKernel.weight; congr 1; ring]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have unit := (direction_norm _ _ (occupied mem)).le
      have cap := covered (u r) unit (eligible k (P r) (Q r)) (interior S s t r)
        (SupplyLabels.eligible_swap k (P r) (Q r)) (by
          intro q hq pos
          have keep : q ∈ S r k := ⟨hr,pass,hq,pos⟩
          exact ⟨⟨hr,keep⟩,hr,reverse keep⟩)
      have loss := SupplyLabels.deficit (u r) k unit (eligible k (P r) (Q r)) ∅
      simp only [notMem_empty, if_false, tsum_zero, add_zero, sdiff_empty] at loss
      change component u k t r ≤ excluded u P Q k r + _ at loss
      change (1-η) * component u k t r ≤ d (u r) (interior S s t r) k
      linarith only [cap,loss,pass.2]
    rw [if_neg (fun h => pass h.2), mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (d_nonneg ..)

end
end APulso.ResidueEligible
