import APulso.CutPeakSum

/-! The extra score for splitting the work at one date and the total
later loss lie in the same interval above the sum of the row peaks.
The two scores that reach the moving right endpoint pick up the same
gap in the limit, so it cancels in their difference. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set MeasureTheory Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r t b : ℝ}

/-- Before testing changes of squared length the error uses just the
loss speeds. This includes the closing date T, even with a positive gap. -/
theorem extra_loss_bound (h : Run u g s T) (hr : r ∈ Ico s T)
    (rt : r < t) (tb : t < b) (bt : b ≤ T) :
    |extra u r t b - ∑' p, loss u t b p| ≤ (∑' p, lossSpeed u g s r T p) * (b-t) := by
  have short : Run u g s b := by
    rcases bt.eq_or_lt with eq | lt
    · exact eq.symm ▸ h
    · exact attained_prefix h ⟨hr.1.trans_lt (rt.trans tb),lt⟩
  have start : r ∈ Ico s b := ⟨hr.1,rt.trans tb⟩
  have diff := (attained_losses h hr.1 rt (tb.trans_le bt)).sub
    (losses_unweighted short start).hasSum
  rw [total_loss short start] at diff
  rw [total_loss short ⟨hr.1.trans rt.le,tb⟩, extra,
    show score u r t + score u t b - score u r b - (TerminalMass.gap u g s b + score u t b) =
      score u r t - (TerminalMass.gap u g s b + score u r b) by ring,
    ← diff.tsum_eq, ← Real.norm_eq_abs, ← tsum_mul_right]
  apply (norm_tsum_le_tsum_norm diff.summable.norm).trans
  refine diff.summable.norm.tsum_le_tsum (fun p => ?_) ((lossSpeed_summable h hr).mul_right _)
  have inc := loss_increment h hr ⟨rt.le,tb.le.trans bt⟩ ⟨(rt.trans tb).le,bt⟩ p
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr tb.le)] at inc
  exact (Real.norm_eq_abs _).le.trans inc

/-- If the later interval has a net loss, the split earns at most that
loss. In the opposite case use the change of the loss measured from r. -/
theorem extra_row_peak (h : Run u g s T) (hr : r ∈ Ico s T)
    (rt : r < t) (tb : t < b) (bt : b < T) (p : Lattice) :
    peakRow u r t b p ≤ loss u r t p + loss u t b p - loss u r b p ∧
    loss u r t p + loss u t b p - loss u r b p - peakRow u r t b p ≤
      lossSpeed u g s r T p * (b-t) + ∫ q in t..b, ‖(g q).val p‖^2 := by
  have short := attained_prefix h ⟨hr.1.trans_lt (rt.trans tb),bt⟩
  have start : r ∈ Ico s b := ⟨hr.1,rt.trans tb⟩
  have middle : t ∈ Ico r b := ⟨rt.le,tb⟩
  constructor
  · have le : peakRow u r t b p ≤ receivedThenSent u r t b p :=
      max_le (min_le_left ..) (le_min (gain_nn ..) (loss_nn ..))
    apply le.trans
    rw [received_eq short start middle p, overlap_eq short start (Ico_subset_Icc_self middle) p]
    linarith only [le_max_left (loss u r b p - loss u r t p) 0]
  by_cases pos : 0 < loss u t b p
  · have inc : loss u r t p ≤ loss u r b p := by
      unfold loss at pos ⊢
      rw [← work_split short start middle p]
      exact max_le_max (le_add_of_nonneg_right
        ((lt_max_iff.mp pos).resolve_right (lt_irrefl _)).le) le_rfl
    linarith only [inc, peakRow_bound h hr ⟨rt.le,tb.trans bt⟩ ⟨tb.le,bt⟩ p]
  have inc := loss_increment h hr ⟨rt.le,(tb.trans bt).le⟩ ⟨(rt.trans tb).le,bt.le⟩ p
  rw [abs_of_nonneg (sub_nonneg.mpr tb.le)] at inc
  have force : 0 ≤ ∫ q in t..b, ‖(g q).val p‖^2 :=
    intervalIntegral.integral_nonneg tb.le fun _ _ => sq_nonneg _
  linarith only [le_of_not_gt pos, (abs_le.mp inc).1, peakRow_nn u r t b p, force]

/-- Keep the middle date fixed while moving the right endpoint. -/
theorem attained_extra_limit (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ioo r T) :
    Tendsto (fun b => extra u r t b) (𝓝[<] T) (𝓝 (extra u r t T)) := by
  have lim := ((attained_score_limit h ⟨hr.1.trans ht.1.le,ht.2⟩).const_add
    (score u r t)).sub (attained_score_limit h hr)
  rw [show score u r t + (TerminalMass.gap u g s T + score u t T) -
    (TerminalMass.gap u g s T + score u r T) = extra u r t T by unfold extra; ring] at lim
  exact lim

/-- A single constant controls both readings at every closing date.
At T the later losses sum to the gap plus the later gains, and the
last square in the peak comes from the trace. -/
theorem extra_peak_bound (h : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ t b, r < t → t < b → b < T →
        extra u r t b ∈ Icc (peak u r t b) (peak u r t b + K * (b-t)) ∧
        score u t b ∈ Icc (peak u r t b) (peak u r t b + K * (b-t))) ∧
      ∀ t ∈ Ioo r T,
        extra u r t T ∈ Icc (peakEnd u r t T) (peakEnd u r t T + K * (T-t)) ∧
        TerminalMass.gap u g s T + score u t T ∈
          Icc (peakEnd u r t T) (peakEnd u r t T + K * (T-t)) := by
  obtain ⟨C,hn,cap⟩ := force_squares h
  let K := (∑' p, lossSpeed u g s r T p) + C
  have both (t b : ℝ) (rt : r < t) (tb : t < b) (bt : b < T) :
      extra u r t b ∈ Icc (peak u r t b) (peak u r t b + K * (b-t)) ∧
      score u t b ∈ Icc (peak u r t b) (peak u r t b + K * (b-t)) := by
    have st := hr.1.trans rt.le
    have ps := peak_sum h st tb bt r
    have compare {f : Lattice → ℝ} {x : ℝ} (sum : HasSum f x)
        (rows : ∀ p, peakRow u r t b p ≤ f p ∧ f p - peakRow u r t b p ≤
          lossSpeed u g s r T p * (b-t) + ∫ q in t..b, ‖(g q).val p‖^2) :
        x ∈ Icc (peak u r t b) (peak u r t b + K * (b-t)) := by
      refine ⟨hasSum_le (fun p => (rows p).1) ps sum, ?_⟩
      rw [add_comm (peak ..), ← sub_le_iff_le_add, ← (sum.sub ps).tsum_eq]
      refine Real.tsum_le_of_sum_le (fun p => sub_nonneg.mpr (rows p).1) fun F => ?_
      apply (Finset.sum_le_sum (s := F) (fun p _ => (rows p).2)).trans
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, show K = _ + C from rfl, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((lossSpeed_summable h hr).sum_le_tsum F (fun p _ => lossSpeed_nn h hr p))
        (sub_nonneg.mpr tb.le)) (cap t b st tb.le bt.le F)
    have later := attained_losses h st tb bt
    have split := ((attained_losses h hr.1 rt (tb.trans bt)).add later).sub
      (attained_losses h hr.1 (rt.trans tb) bt)
    exact ⟨compare split (extra_row_peak h hr rt tb bt), compare later (fun p =>
      ⟨peakRow_le .., peakRow_bound h hr ⟨rt.le,tb.trans bt⟩ ⟨tb.le,bt⟩ p⟩)⟩
  refine ⟨K, add_nonneg (tsum_nonneg (lossSpeed_nn h hr)) hn, both, fun t ht => ?_⟩
  have left := peak_end_limit h hr ht
  have lim : Tendsto (fun b => b) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have right := left.add ((lim.sub_const t).const_mul K)
  have close {f : ℝ → ℝ} {x : ℝ} (tend : Tendsto f (𝓝[<] T) (𝓝 x))
      (bounds : ∀ b ∈ Ioo t T, f b ∈ Icc (peak u r t b) (peak u r t b + K * (b-t))) :
      x ∈ Icc (peakEnd u r t T) (peakEnd u r t T + K * (T-t)) := by
    refine ⟨le_of_tendsto_of_tendsto left tend ?_, le_of_tendsto_of_tendsto tend right ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb using (bounds b hb).1
    · filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb using (bounds b hb).2
  exact ⟨close (attained_extra_limit h hr ht) (fun b hb => (both t b ht.1 hb.1 hb.2).1),
    close (attained_score_limit h ⟨hr.1.trans ht.1.le,ht.2⟩)
      (fun b hb => (both t b ht.1 hb.1 hb.2).2)⟩

/-- The extra score is within one linear error of half the sum of the
absolute net work and the gap. The factor on the right is independent of t. -/
theorem extra_totalAbs_half (h : Run u g s T) (hr : r ∈ Ico s T) :
    ∀ t ∈ Ioo r T, |extra u r t T - (totalAbs u T t + TerminalMass.gap u g s T) / 2| ≤
      (∑' p, lossSpeed u g s r T p) * (T-t) := by
  intro t ht
  have st : t ∈ Ico s T := ⟨hr.1.trans ht.1.le,ht.2⟩
  have diff := extra_loss_bound h hr ht.1 ht.2 le_rfl
  rw [total_loss h st] at diff
  rw [totalAbs_eq h st, show (TerminalMass.gap u g s T + 2 * score u t T +
    TerminalMass.gap u g s T) / 2 = TerminalMass.gap u g s T + score u t T by ring]
  exact diff

/-- Even on a missed date both errors are little-o of the square root
of the remaining time. When the gap is zero the comparison is with V/2. -/
theorem extra_peak_rate (h : Run u g s T) (hr : r ∈ Ico s T) :
    Small T (fun t => |extra u r t T - (totalAbs u T t + TerminalMass.gap u g s T) / 2|) ∧
    Small T (fun t => |peakEnd u r t T - (totalAbs u T t + TerminalMass.gap u g s T) / 2|) := by
  constructor
  · intro ε pos
    filter_upwards [Ioo_mem_nhdsLT hr.2, small_linear T (∑' p, lossSpeed u g s r T p) ε pos]
      with t ht lin using (extra_totalAbs_half h hr t ht).trans lin
  obtain ⟨K,_,_,cap⟩ := extra_peak_bound h hr
  intro ε pos
  filter_upwards [Ioo_mem_nhdsLT hr.2, small_linear T K ε pos] with t ht lin
  obtain ⟨lower,upper⟩ := (cap t ht).2
  apply le_trans _ lin
  rw [totalAbs_eq h ⟨hr.1.trans ht.1.le,ht.2⟩, abs_le]
  constructor <;> linarith only [lower,upper]

end
end APulso.CutFlow
