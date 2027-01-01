import APulso.CutThree
import APulso.CutPeakCount

/-! At arbitrarily late middle dates a single finite set of rows can
witness the lower bound for every later attained date. The threshold
works for every fixed start. Even after the last date is chosen,
many rows may be discarded. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r c : ℝ}

/-- The absolute coefficient α retained after the deletions in (154). -/
def peakThreshold : ℝ := workThreshold / 16

theorem peakThreshold_pos : 0 < peakThreshold := div_pos workThreshold_pos (by norm_num)

/-- The score is large for every later attained date. We can find
these middle dates before fixing a start or a deletion allowance. -/
theorem score_bound_of_slope (h : Run u g s T) (hc : 0 < c)
    (high : ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t)) :
    ∃ᶠ t in 𝓝[<] T, ∀ b, t < b → b < T →
      4 * (c/1000/16) * (Real.sqrt (T-t) - Real.sqrt (T-b)) < score u t b := by
  have bad : ¬ ∀ᶠ t in 𝓝[<] T, ∃ b ∈ Ioo t T,
      2 * score u t b ≤ c/1000/2 * (Real.sqrt (T-t) - Real.sqrt (T-b)) :=
    fun test => not_totalAbs_bound_of_slope h hc high (totalAbs_of_score_drop h (by positivity) test)
  refine (not_eventually.mp bad).mono fun t ht b tb bt => lt_of_not_ge fun cheap => ?_
  refine ht ⟨b,⟨tb,bt⟩,?_⟩
  linarith only [cheap]

/-- Failure forces a fixed lower bound on the score at arbitrarily
late starts, simultaneously for every later attained date. -/
theorem missed_score_bound (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ᶠ t in 𝓝[<] T, ∀ b, t < b → b < T →
      4 * peakThreshold * (Real.sqrt (T-t) - Real.sqrt (T-b)) < score u t b :=
  score_bound_of_slope h (by norm_num) (missed_slope_bound h miss)

/-- At a fixed middle date the cost of discarding the tail is linear
in the duration, uniformly in the later date. Additional deletions
have arbitrarily small cost per row beyond a fixed allowance. -/
private theorem away_bound (h : Run u g s T) (hr : r ∈ Ico s T) {δ : ℝ} (pos : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, r < t → t < T → ∃ F : Finset Lattice,
      ∀ (H : Finset Lattice) b, t < b → b < T →
        score u t b ≤ (∑ p ∈ F \ H, peakRow u r t b p) + (K + δ * H.card) * (b-t) := by
  obtain ⟨A,ha,cap⟩ := peak_sandwich h hr
  obtain ⟨C,hc,fixed⟩ := peak_card_small h pos
  refine ⟨A+C+1,by positivity,fun t rt ht => ?_⟩
  obtain ⟨F,approx⟩ := peak_approx h hr rt ht zero_lt_one
  refine ⟨F,fun H b tb bt => ?_⟩
  have sub : F ⊆ (F \ H) ∪ H := by
    intro p hp
    by_cases keep : p ∈ H
    · exact Finset.mem_union_right _ keep
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,keep⟩)
  have split := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => peakRow_nn u r t b p)
  rw [Finset.sum_union Finset.sdiff_disjoint] at split
  linarith only [(cap t b rt tb bt).2,fixed H r t b (hr.1.trans rt.le) tb bt,
    approx b tb bt,split]

/-- Keep one quarter of the score coefficient after cutting to a finite
list and allowing deletions. The list is chosen before the closing date. -/
theorem witness_bound_of_slope (h : Run u g s T) (hc : 0 < c)
    (high : ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t)) :
    ∀ r ∈ Ico s T, ∀ R : ℝ,
      ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
        ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R → ∀ b, t < b → b < T →
          c/1000/16 * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F \ H, peakRow u r t b p := by
  intro r hr R
  let α := c/1000/16
  have pos : 0 < α := by unfold α; positivity
  let δ := α / (|R|+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,approx⟩ := away_bound h hr hd
  have lim : Tendsto (fun t => 2*K * Real.sqrt (T-t)) (𝓝[<] T) (𝓝 0) := by
    have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa using (idt.const_sub T).sqrt.const_mul (2*K)
  have small := lim.eventually (gt_mem_nhds pos)
  have late : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo r T := Ioo_mem_nhdsLT hr.2
  refine ((score_bound_of_slope h hc high).and_eventually (late.and small)).mono ?_
  rintro t ⟨bad,ht,lin⟩
  obtain ⟨F,cap⟩ := approx t ht.1 ht.2
  refine ⟨ht.1,ht.2,F,fun H budget b tb bt => ?_⟩
  have pay : δ * (H.card * Real.sqrt (T-t)) ≤ α := by
    refine (mul_le_mul_of_nonneg_left
      (budget.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) hd.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity : |R|+1 ≠ 0)
  have drop := Real.sqrt_le_sqrt (sub_le_sub_left tb.le T)
  have bound : (K + δ * H.card) * (Real.sqrt (T-t) + Real.sqrt (T-b)) ≤ 3 * α := by
    linarith only [le_of_lt lin,pay,mul_le_mul_of_nonneg_left drop
      (by positivity : 0 ≤ K + δ * H.card)]
  have fee := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr drop)
  rw [mul_assoc (K + δ * H.card), ← sq_sub_sq, Real.sq_sqrt (sub_nonneg.mpr ht.2.le),
    Real.sq_sqrt (sub_nonneg.mpr bt.le), sub_sub_sub_cancel_left] at fee
  unfold α at fee
  linarith only [bad b tb bt,cap H b tb bt,fee]

/-- The same positive threshold works independently of the first date
and of the multiple of the reciprocal square root allowed for deletions.
The finite set is chosen before both the last date and the deletions. -/
theorem missed_witness_bound (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∀ r ∈ Ico s T, ∀ R : ℝ,
      ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
        ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R → ∀ b, t < b → b < T →
          peakThreshold * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F \ H, peakRow u r t b p :=
  witness_bound_of_slope h (by norm_num) (missed_slope_bound h miss)

theorem missed_witness_scale (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ico s T, ∀ R : ℝ,
      ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
        ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R → ∀ b, t < b → b < T →
          ε * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F \ H, peakRow u r t b p :=
  ⟨peakThreshold, peakThreshold_pos, missed_witness_bound h miss⟩

theorem missed_witness_count (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ico s T, ∀ N : ℕ,
      ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
        ∀ H : Finset Lattice, H.card ≤ N → ∀ b, t < b → b < T →
          ε * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F \ H, peakRow u r t b p := by
  obtain ⟨ε,pos,all⟩ := missed_witness_scale h miss
  refine ⟨ε,pos,fun r hr N => ?_⟩
  have late : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T-1) T := Ioo_mem_nhdsLT (sub_lt_self T zero_lt_one)
  refine ((all r hr N).and_eventually late).mono ?_
  rintro t ⟨⟨rt,ht,F,large⟩,near⟩
  refine ⟨rt,ht,F,fun H budget => large H ?_⟩
  have root : Real.sqrt (T-t) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [near.1]⟩
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) root).trans (Nat.cast_le.mpr budget)

theorem missed_witness_away (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ico s T, ∀ H : Finset Lattice,
      ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice, Disjoint F H ∧
        ∀ b, t < b → b < T →
          ε * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F, peakRow u r t b p := by
  obtain ⟨ε,pos,all⟩ := missed_witness_count h miss
  refine ⟨ε,pos,fun r hr H => (all r hr H.card).mono ?_⟩
  rintro t ⟨rt,ht,F,large⟩
  exact ⟨rt,ht,F \ H,Finset.sdiff_disjoint,large H le_rfl⟩

theorem missed_witness (h : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
      ∀ b, t < b → b < T →
        ε * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F, peakRow u r t b p := by
  obtain ⟨ε,pos,all⟩ := missed_witness_away h miss
  refine ⟨ε,pos,(all r hr ∅).mono ?_⟩
  rintro t ⟨rt,ht,F,_,large⟩
  exact ⟨rt,ht,F,large⟩

end
end APulso.CutFlow
