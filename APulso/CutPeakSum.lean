import APulso.CutPeak
import APulso.CutShort

/-! At three attained dates compare the score with the part earned on rows
whose middle squared coefficient is larger than at both ends. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set MeasureTheory Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r t b : ℝ}

/-- A common split, with a rise and fall in the same row as each reversal. -/
def peak (u : ℝ → State) (r t b : ℝ) := ∑' p, peakRow u r t b p

theorem peak_sum (h : Run u g s T) (st : s ≤ t) (tb : t < b) (bt : b < T) (r : ℝ) :
    HasSum (peakRow u r t b) (peak u r t b) :=
  (Summable.of_nonneg_of_le (peakRow_nn u r t b) (peakRow_le u r t b)
    (attained_losses h st tb bt).summable).hasSum

/-- One force cost per unit time suffices on every finite list of rows. -/
theorem force_squares (h : Run u g s T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t b, s ≤ t → t ≤ b → b ≤ T → ∀ F : Finset Lattice,
      (∑ p ∈ F, ∫ q in t..b, ‖(g q).val p‖^2) ≤ C * (b-t) := by
  obtain ⟨C,cap⟩ := isCompact_Icc.bddAbove_image (RelayCost.energy_cont h.force3)
  refine ⟨C,(energy_nn _).trans (cap (mem_image_of_mem _ (left_mem_Icc.mpr h.lt.le))),
    fun t b st tb bt F => ?_⟩
  let f (p : Lattice) (q : ℝ) := ‖(g q).val p‖^2
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume t b :=
    (((OutputMass.row_cont h.force3 p).norm.pow 2).mono
      (Icc_subset_Icc st bt)).intervalIntegrable_of_Icc tb
  have total : IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume t b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have bound := intervalIntegral.integral_mono_on tb total
    (intervalIntegrable_const (c := C)) (fun q hq => by
      have sq := LineSupply.energy_sum (g q)
      exact ((sq.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq sq.tsum_eq).trans
        (cap (mem_image_of_mem _ (Icc_subset_Icc st bt hq))))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at bound
  exact (intervalIntegral.integral_finsetSum each).symm.le.trans bound

/-- The comparison constant is uniform over the two later dates. -/
theorem peak_sandwich (h : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t b, r < t → t < b → b < T →
      peak u r t b ≤ score u t b ∧ score u t b ≤ peak u r t b + K * (b-t) := by
  obtain ⟨C,hn,cap⟩ := force_squares h
  refine ⟨(∑' p, lossSpeed u g s r T p) + C,
    add_nonneg (tsum_nonneg (lossSpeed_nn h hr)) hn, fun t b rt tb bt => ?_⟩
  have st := hr.1.trans rt.le
  have l := attained_losses h st tb bt
  have p := peak_sum h st tb bt r
  constructor
  · exact hasSum_le (peakRow_le u r t b) p l
  rw [add_comm (peak ..), ← sub_le_iff_le_add, ← (l.sub p).tsum_eq]
  refine Real.tsum_le_of_sum_le (fun q => sub_nonneg.mpr (peakRow_le u r t b q)) fun F => ?_
  apply (Finset.sum_le_sum (s := F)
    (fun q _ => peakRow_bound h hr ⟨rt.le,tb.trans bt⟩ ⟨tb.le,bt⟩ q)).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((lossSpeed_summable h hr).sum_le_tsum F (fun q _ => lossSpeed_nn h hr q))
    (sub_nonneg.mpr tb.le)) (cap t b st tb.le bt.le F)

/-- At T the final square comes from the settled row, independently of u T. -/
def peakEnd (u : ℝ → State) (r t T : ℝ) : ℝ :=
  ∑' p, max (min (receivedThenSent u r t T p)
    (min (‖(u t).val p‖^2 - ‖(u r).val p‖^2) (‖(u t).val p‖^2 - ‖trace u T p‖^2))) 0

/-- Hold the middle date fixed. The early gain gives a summable bound
independent of how far the right endpoint moves. -/
theorem peak_end_limit (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ioo r T) :
    Tendsto (fun b => peak u r t b) (𝓝[<] T) (𝓝 (peakEnd u r t T)) := by
  have st := hr.1.trans_lt ht.1
  refine tendsto_tsum_of_dominated_convergence
    (gains (attained_prefix h ⟨st,ht.2⟩) ⟨hr.1,ht.1⟩) (fun p => ?_) ?_
  · have ll : Tendsto (fun b => loss u t b p) (𝓝[<] T) (𝓝 (loss u t T p)) :=
      (attained_out_limit h ⟨st.le,ht.2⟩ p).max tendsto_const_nhds
    exact ((tendsto_const_nhds.min ll).min
      (tendsto_const_nhds.min (tendsto_const_nhds.sub ((h.tendsto p).norm.pow 2)))).max
        tendsto_const_nhds
  · exact Eventually.of_forall fun b p => by
      rw [Real.norm_of_nonneg (peakRow_nn u r t b p)]
      exact max_le ((min_le_left ..).trans (min_le_left ..)) (gain_nn ..)

theorem peak_end_sandwich (h : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo r T,
      peakEnd u r t T ≤ TerminalMass.gap u g s T + score u t T ∧
      TerminalMass.gap u g s T + score u t T ≤ peakEnd u r t T + K * (T-t) := by
  obtain ⟨K,hK,all⟩ := peak_sandwich h hr
  refine ⟨K,hK,fun t ht => ?_⟩
  have left := peak_end_limit h hr ht
  have right := attained_score_limit h ⟨hr.1.trans ht.1.le,ht.2⟩
  have lim : Tendsto (fun b => b) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  constructor
  · refine le_of_tendsto_of_tendsto left right ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb using (all t b ht.1 hb.1 hb.2).1
  · refine le_of_tendsto_of_tendsto right (left.add ((lim.sub_const t).const_mul K)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb using (all t b ht.1 hb.1 hb.2).2

/-- Now move the middle date too. Both actual changes of squared length
can be required without changing the limiting discrepancy. -/
theorem peak_limit (h : Run u g s T) (hr : r ∈ Ico s T) :
    Tendsto (fun t => peakEnd u r t T) (𝓝[<] T) (𝓝 (TerminalMass.gap u g s T)) := by
  obtain ⟨K,_,cap⟩ := peak_end_sandwich h hr
  have lim : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have upper : Tendsto (fun t => TerminalMass.gap u g s T + score u t T) (𝓝[<] T)
      (𝓝 (TerminalMass.gap u g s T)) := by
    simpa only [score, add_zero] using (late h).const_add (TerminalMass.gap u g s T)
  have lower := upper.sub ((lim.const_sub T).const_mul K)
  rw [sub_self,mul_zero,sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht using sub_le_iff_le_add.mpr (cap t ht).2
  · filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht using (cap t ht).1

end
end APulso.CutFlow
