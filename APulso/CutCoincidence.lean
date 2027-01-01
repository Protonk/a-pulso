import APulso.CutSquareTest
import APulso.CutDiagonal

/-! Test a join by simultaneous giving on different rows. Count ordered
pairs and leave out the real field's reflected copy of each row. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

/-- At each date both rows must have passed all four tests. -/
def pairRate (u g : ℝ → State) (r t : ℝ) (F : Finset Lattice) : ℝ :=
  ∑ p ∈ F, ∑ k ∈ F, if k = p ∨ k = -p then 0 else matched u g r t p * matched u g r t k

private theorem omit_reflections (f : Lattice → ℝ) (F : Finset Lattice) :
    (∑ p ∈ F, f p)^2 ≤
      (∑ p ∈ F, ∑ k ∈ F, if k = p ∨ k = -p then 0 else f p * f k) +
      2 * ∑ p ∈ F, (f p)^2 := by
  let d (p k : Lattice) := if k = p ∨ k = -p then (f p)^2 else 0
  have bound : (∑ p ∈ F, ∑ k ∈ F, d p k) ≤ 2 * ∑ p ∈ F, (f p)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [d,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have sub : (F.filter fun k => k = p ∨ k = -p) ⊆ {p,-p} := by
      intro k hk
      simpa using (Finset.mem_filter.mp hk).2
    have small := (Finset.card_le_card sub).trans (show ({p,-p} : Finset Lattice).card ≤ 2 by
      simpa using Finset.card_insert_le p ({-p} : Finset Lattice))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (sq_nonneg _)
  have rev : (∑ p ∈ F, ∑ k ∈ F, d k p) ≤ 2 * ∑ p ∈ F, (f p)^2 := by
    rw [Finset.sum_comm]
    exact bound
  have price : (∑ p ∈ F, ∑ k ∈ F, (d p k + d k p) / 2) ≤ 2 * ∑ p ∈ F, (f p)^2 := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [bound,rev]
  apply le_trans _ (add_le_add le_rfl price)
  rw [sq,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have sym : (p = k ∨ p = -k) ↔ (k = p ∨ k = -p) :=
    or_congr eq_comm (by constructor <;> intro h <;> rw [h,neg_neg])
  simp only [d,sym]
  split
  · nlinarith only [sq_nonneg (f p - f k)]
  · simp

theorem pairRate_bounds (u g : ℝ → State) (r q : ℝ) (F : Finset Lattice) :
    0 ≤ pairRate u g r q F ∧
    pairRate u g r q F ≤ (∑ p ∈ F, matched u g r q p)^2 ∧
    (∑ p ∈ F, matched u g r q p)^2 ≤ pairRate u g r q F +
      2 * ∑ p ∈ F, (matched u g r q p)^2 := by
  refine ⟨?_,?_,omit_reflections _ _⟩
  · refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun k _ => ?_
    exact ite_nonneg le_rfl (mul_nonneg (matched_nn ..) (matched_nn ..))
  · rw [sq,Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    split
    · exact mul_nonneg (matched_nn ..) (matched_nn ..)
    · exact le_rfl

/-- Every fixed list works through the endpoint, even on a miss. -/
theorem pairRate_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    IntervalIntegrable (fun q => pairRate u g r q F) volume r T := by
  have major := matched_sum_sq_integrable_end run hr F
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2.le] at major ⊢
  refine Integrable.mono' major ?_ (Eventually.of_forall fun q => ?_)
  · unfold pairRate
    refine F.aestronglyMeasurable_fun_sum (fun p _ =>
      F.aestronglyMeasurable_fun_sum (fun k _ => ?_))
    by_cases h : k = p ∨ k = -p
    · simp only [if_pos h]
      exact aestronglyMeasurable_const
    · simp only [if_neg h]
      exact (matched_measurable run hr p).mul (matched_measurable run hr k)
  · obtain ⟨nn,cap,_⟩ := pairRate_bounds u g r q F
    rw [Real.norm_of_nonneg nn]
    exact cap

/-- Uniformly bounded simultaneous giving on different rows is
equivalent to joining. A row and its reflection never count as a pair. -/
theorem pair_criterion (run : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ ∃ B : ℝ, ∀ b ∈ Ioo r T, ∀ F : Finset Lattice,
      (∫ q in r..b, pairRate u g r q F) ≤ B := by
  have part (F) (b) (hb : b ∈ Ioo r T) :
      IntervalIntegrable (fun q => pairRate u g r q F) volume r b := by
    refine (pairRate_integrable run hr F).mono_set ?_
    rw [uIcc_of_le hb.1.le,uIcc_of_le hr.2.le]
    exact Icc_subset_Icc_right hb.2.le
  rw [matched_tally_criterion run hr]
  constructor
  · rintro ⟨B,bound⟩
    refine ⟨B,fun b hb F => le_trans ?_ (bound b hb F)⟩
    exact intervalIntegral.integral_mono_on hb.1.le (part F b hb)
      (matched_sum_sq_integrable run hr le_rfl hb.1.le hb.2 F)
      (fun q _ => (pairRate_bounds u g r q F).2.1)
  · rintro ⟨B,bound⟩
    obtain ⟨D,cap⟩ := diagonal_bound run hr
    refine ⟨B+2*D,fun b hb F => ?_⟩
    have diag := (diagonal_integrable run hr F le_rfl hb).const_mul 2
    have le := intervalIntegral.integral_mono_on hb.1.le
      (matched_sum_sq_integrable run hr le_rfl hb.1.le hb.2 F)
      ((part F b hb).add diag) (fun q _ => (pairRate_bounds u g r q F).2.2)
    rw [intervalIntegral.integral_add (part F b hb) diag,intervalIntegral.integral_const_mul] at le
    exact le.trans (add_le_add (bound b hb F)
      (mul_le_mul_of_nonneg_left (cap F b hb) zero_le_two))

/-- The diagonal costs arbitrarily little on every sufficiently late
interval, uniformly over lists. The list can change at the next step. -/
private theorem diagonal_tail (run : Run u g s T) (hr : r ∈ Ico s T)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ b ∈ Ioo t T, ∀ F : Finset Lattice,
      (∫ q in t..b, ∑ p ∈ F, (matched u g r q p)^2) < ε := by
  let total (q : ℝ) := ∑' p, (matched u g r q p)^2
  have all := diagonal_series_integrable run hr
  have cont := intervalIntegral.continuousOn_primitive_interval' all right_mem_uIcc
  rw [uIcc_of_le hr.2.le] at cont
  have lim := (cont T (right_mem_Icc.mpr hr.2.le)).mono_left
    (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hr.2))
  have tend : Tendsto (fun t => ∫ q in t..T, total q) (𝓝[<] T) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same,neg_zero,← intervalIntegral.integral_symm T] using lim.neg
  filter_upwards [tend.eventually (gt_mem_nhds pos),Ioo_mem_nhdsLT hr.2] with t small ht
  intro b hb F
  exact lt_of_le_of_lt (diagonal_interval_le run hr ht.1.le hb F) small

/-- Even after retiring any finite collection of rows, one can take
a fresh list on a later interval. The lower bound is independent of
the retired list. Its reflections can be included in that list. -/
theorem pair_blocks_avoiding (run : Run u g s T) (hr : r ∈ Ico s T)
    {c : ℝ} (hc : 0 < c)
    (high : ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t))
    (H : Finset Lattice) :
    ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice, Disjoint F H ∧
      (c/64000)^2 / 2 < ∫ q in t..quarterLeft T t, pairRate u g r q F := by
  have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have lim : Tendsto (fun t => H.card * Real.sqrt (T-t)) (𝓝[<] T) (𝓝 0) := by
    simpa using (idt.const_sub T).sqrt.const_mul (H.card : ℝ)
  have small := diagonal_tail run hr (by positivity : 0 < (c/64000)^2 / 4)
  refine ((matched_square_blocks run hc high hr 1).and_eventually
    (small.and (lim.eventually (gt_mem_nhds zero_lt_one)))).mono ?_
  rintro t ⟨⟨rt,lt,A,pay⟩,tail,fit⟩
  let F := A \ H
  refine ⟨rt,lt,F,Finset.sdiff_disjoint,?_⟩
  obtain ⟨tb,bt⟩ := quarterLeft_dates lt
  have sub : uIcc t (quarterLeft T t) ⊆ uIcc r T := by
    rw [uIcc_of_le tb.le,uIcc_of_le hr.2.le]
    exact Icc_subset_Icc rt.le bt.le
  have pairs := (pairRate_integrable run hr F).mono_set sub
  have diag := diagonal_integrable run hr F rt.le (show quarterLeft T t ∈ Ioo t T from ⟨tb,bt⟩)
  have large := (pay H fit.le).trans_le (intervalIntegral.integral_mono_on tb.le
    (matched_sum_sq_integrable run hr rt.le tb.le bt F) (pairs.add (diag.const_mul 2))
      (fun q _ => (pairRate_bounds u g r q F).2.2))
  rw [intervalIntegral.integral_add pairs (diag.const_mul 2),intervalIntegral.integral_const_mul]
    at large
  linarith only [large,tail _ ⟨tb,bt⟩ F]

end
end APulso.CutFlow
