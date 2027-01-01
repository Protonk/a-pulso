import APulso.TallyCrowd
import APulso.TallyWeight

/-! Remove the weight and both strip restrictions without lowering
the credit of any ordered pair. The full matched diagonal controls
the later strip uniformly in the list and the strip width. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r a t b L : ℝ}

private theorem readRates (F : Finset Lattice) (R : Lattice → ℝ → ℝ)
    (ab : a ≤ b) (nn : ∀ p x, 0 ≤ R p x)
    (hi : ∀ p, IntervalIntegrable (fun x => (R p x)^2) volume a b) :
    RectRates F R (fun p => Real.sqrt (∫ x in a..b, (R p x)^2)) a b :=
  ⟨ab,fun p _ x _ => nn p x,fun p _ => hi p,fun _ _ =>
    (Real.sq_sqrt (intervalIntegral.integral_nonneg ab (fun _ _ => sq_nonneg _))).ge⟩

/-- Both entries for each retained pair can only increase when read
on the original receiving and giving rates. -/
theorem stripCredit_le (run : Run u g s T) (hr : r ∈ Ico s T) (ra : r ≤ a)
    (at' : a < t) (tb : t < b) (bt : b < T) (lp : 0 < L) (σ : ℝ) (F : Finset Lattice) :
    twoCredit F (weightedStrip u g r a t σ L) (upperStrip u g r t σ) a t b ≤
      twoCredit F (fun p x => receiving u g r x p) (fun p y => matched u g r y p) a t b := by
  have lt := tb.trans bt
  have rt := ra.trans at'.le
  have weight (p x) := weightedStrip_le u g r a t σ x lp p
  have early := readRates F (weightedStrip u g r a t σ L) at'.le (fun p x => (weight p x).1)
    (weightedStrip_sq_integrable run hr ra at'.le lt σ lp)
  have full := readRates F (fun p x => receiving u g r x p) at'.le
    (fun _ _ => receiving_nn ..) (fun p =>
      on_part (receiving_sq_integrable run hr p) ra at'.le lt.le)
  have late := readRates F (upperStrip u g r t σ) tb.le (fun _ _ => upperStrip_nn ..)
    (fun p => on_part (upperStrip_sq_integrable run hr t σ p) rt tb.le bt.le)
  have gifts := readRates F (fun p y => matched u g r y p) tb.le
    (fun _ _ => matched_nn ..) (fun p => by
      simpa only [Finset.sum_singleton] using matched_sum_sq_integrable run hr rt tb.le bt {p})
  unfold twoCredit
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => ?_
  split
  · exact le_rfl
  refine min_le_min (intervalIntegral.integral_mono_on at'.le
    (early.integrable_product hp hk) (full.integrable_product hp hk) ?_)
    (intervalIntegral.integral_mono_on tb.le
      (late.integrable_product hp hk) (gifts.integrable_product hp hk) ?_)
  · intro x _
    exact mul_le_mul ((weight p x).2.trans (lowerStrip_le ..))
      ((weight k x).2.trans (lowerStrip_le ..)) (weight k x).1 (receiving_nn ..)
  · exact fun _ _ => mul_le_mul (upperStrip_le ..) (upperStrip_le ..)
      (upperStrip_nn ..) (matched_nn ..)

/-- Choose the cutoff before the closing date, list and strip width.
The integral of the whole matched diagonal tends to zero on the tail. -/
theorem strip_diagonal_late (run : Run u g s T) (hr : r ∈ Ico s T)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ z < T, ∀ t b : ℝ, z < t → r < t → t < b → b < T →
      ∀ (F : Finset Lattice) (σ : ℝ),
        (∫ y in t..b, ∑ p ∈ F, (upperStrip u g r t σ p y)^2) < ε := by
  let total (q : ℝ) := ∑' p, (matched u g r q p)^2
  have cont := intervalIntegral.continuousOn_primitive_interval'
    (diagonal_series_integrable run hr) right_mem_uIcc
  rw [uIcc_of_le hr.2.le] at cont
  have lim := (cont T (right_mem_Icc.mpr hr.2.le)).mono_left
    (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hr.2))
  have tail : Tendsto (fun t => ∫ y in t..T, total y) (𝓝[<] T) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same,neg_zero,← intervalIntegral.integral_symm T]
      using lim.neg
  obtain ⟨z,zt,small⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (tail.eventually (gt_mem_nhds ep))
  refine ⟨z,zt,?_⟩
  intro t b zt' rt tb bt F σ
  have late := readRates F (upperStrip u g r t σ) tb.le (fun _ _ => upperStrip_nn ..)
    (fun p => on_part (upperStrip_sq_integrable run hr t σ p) rt.le tb.le bt.le)
  have hb : b ∈ Ioo t T := ⟨tb,bt⟩
  refine lt_of_le_of_lt (le_trans ?_ (diagonal_interval_le run hr rt.le hb F))
    (small (show t ∈ Ico z T from ⟨zt'.le,tb.trans bt⟩))
  exact intervalIntegral.integral_mono_on tb.le late.sumSquares
    (diagonal_integrable run hr F rt.le hb) (fun _ _ => Finset.sum_le_sum fun _ _ =>
      pow_le_pow_left₀ (upperStrip_nn ..) (upperStrip_le ..) 2)

end
end APulso.CutFlow
