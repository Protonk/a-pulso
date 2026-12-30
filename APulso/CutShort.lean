import APulso.CutScoreRate

/-! Use only attained dates to test the work on short intervals.
The total absolute work integrated row by row on [t,b] has a left
limit as b tends to T. This limit includes one extra copy of the gap. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r t b K : ℝ} {f : ℝ → ℝ → ℝ}

/-- One duration bound works for all choices of both attained dates. -/
def Short (r T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t b, r < t → t < b → b < T →
    b - t < δ → f t b ≤ ε * Real.sqrt (b - t)

theorem attained_prefix (h : Run u g s T) (hb : b ∈ Ioo s T) : Run u g s b :=
  ⟨hb.1,h.force.mono (Icc_subset_Icc_right hb.2.le),
    fun q hq => h.arc q ⟨hq.1,hq.2.trans hb.2⟩⟩

private theorem attained_zero (h : Run u g s T) (hb : b ∈ Ioo s T) :
    TerminalMass.gap u g s b = 0 :=
  (attained_prefix h hb).gap_zero (v := u) (fun _ _ => rfl) (h.arc b ⟨hb.1.le,hb.2⟩)

/-- An attained right endpoint has no missing mass. Thus total
absolute net work is exactly twice the total net gains. -/
theorem attained_totalAbs (h : Run u g s T) (st : s ≤ t) (tb : t < b) (bt : b < T) :
    totalAbs u b t = 2 * score u t b := by
  have hb : b ∈ Ioo s T := ⟨st.trans_lt tb,bt⟩
  rw [totalAbs_eq (attained_prefix h hb) ⟨st,tb⟩, attained_zero h hb, zero_add]

theorem attained_abs_sum (h : Run u g s T) (st : s ≤ t) (tb : t < b) (bt : b < T) :
    HasSum (fun p => |∫ q in t..b, out (u q) {p}|) (2 * score u t b) := by
  rw [← attained_totalAbs h st tb bt]
  exact (rows (attained_prefix h ⟨st.trans_lt tb,bt⟩) ⟨st,tb⟩).summable.abs.hasSum

theorem attained_losses (h : Run u g s T) (st : s ≤ t) (tb : t < b) (bt : b < T) :
    HasSum (loss u t b) (score u t b) := by
  have hb : b ∈ Ioo s T := ⟨st.trans_lt tb,bt⟩
  have sum := (losses_unweighted (attained_prefix h hb) ⟨st,tb⟩).hasSum
  rwa [total_loss (attained_prefix h hb) ⟨st,tb⟩, attained_zero h hb, zero_add] at sum

theorem attained_abs_finite (h : Run u g s T) (st : s ≤ t) (tb : t < b) (bt : b < T)
    (F : Finset Lattice) : (∑ p ∈ F, |∫ q in t..b, out (u q) {p}|) ≤ 2 * score u t b := by
  have sum := attained_abs_sum h st tb bt
  exact (sum.summable.sum_le_tsum F (fun _ _ => abs_nonneg _)).trans_eq sum.tsum_eq

/-- As the end moves, each fixed row converges to its terminal reading. -/
theorem attained_out_limit (h : Run u g s T) (ht : t ∈ Ico s T) (p : Lattice) :
    Tendsto (fun b => ∫ q in t..b, out (u q) {p}) (𝓝[<] T)
      (𝓝 (∫ q in t..T, out (u q) {p})) := by
  have c := intervalIntegral.continuousOn_primitive_interval' (integrable h ht {p}) left_mem_uIcc
  rw [uIcc_of_le ht.2.le] at c
  exact (c T (right_mem_Icc.mpr ht.2.le)).mono_left
    (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT ht.2))

/-- For the full sum of positive parts the same limit carries the gap.
Keep the starting date t fixed. -/
theorem attained_score_limit (h : Run u g s T) (ht : t ∈ Ico s T) :
    Tendsto (fun b => score u t b) (𝓝[<] T)
      (𝓝 (TerminalMass.gap u g s T + score u t T)) := by
  have lim := ((extra_limit h ht).add_const (score u t T)).sub (late h)
  rw [sub_zero] at lim
  refine lim.congr' (Eventually.of_forall fun b => ?_)
  change extra u t b T + score u t T - score u b T = score u t b
  rw [extra, sub_add_cancel, add_sub_cancel_right]

theorem attained_totalAbs_limit (h : Run u g s T) (ht : t ∈ Ico s T) :
    Tendsto (fun b => totalAbs u b t) (𝓝[<] T)
      (𝓝 (TerminalMass.gap u g s T + totalAbs u T t)) := by
  have lim := (attained_score_limit h ht).const_mul 2
  rw [totalAbs_eq h ht, show TerminalMass.gap u g s T +
      (TerminalMass.gap u g s T + 2 * score u t T) =
      2 * (TerminalMass.gap u g s T + score u t T) by ring]
  refine lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb
  exact (attained_totalAbs h ht.1 hb.1 hb.2).symm

/-- Commuting the terminal limit with this particular absolute sum
is equivalent to strong convergence of the velocity. -/
theorem attained_totalAbs_cont_iff (h : Run u g s T) (ht : t ∈ Ico s T) :
    Tendsto (fun b => totalAbs u b t) (𝓝[<] T) (𝓝 (totalAbs u T t)) ↔
      TerminalMass.gap u g s T = 0 := by
  have lim := attained_totalAbs_limit h ht
  constructor
  · intro cont
    linarith only [tendsto_nhds_unique lim cont]
  intro zero
  rwa [zero,zero_add] at lim

/-- A uniform short-interval bound for a reading that misses at most a
linear part of the score suffices at the terminal date. The reading f
need not have a terminal value or any continuity. -/
theorem small_of_short (h : Run u g s T) (hr : r ∈ Ico s T) (hK : 0 ≤ K)
    (upper : ∀ t b, r < t → t < b → b < T → score u t b ≤ f t b + K * (b-t))
    (test : Short r T f) : Small T (totalAbs u T) := by
  intro ε pos
  have quarter : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,close⟩ := test (ε/4) quarter
  filter_upwards [Ioo_mem_nhdsLT hr.2, Ioo_mem_nhdsLT (sub_lt_self T hδ),
    small_linear T K (ε/4) quarter] with t ht near lin
  have st : t ∈ Ico s T := ⟨hr.1.trans ht.1.le,ht.2⟩
  refine (le_add_of_nonneg_left h.gap_nonneg).trans
    (le_of_tendsto (attained_totalAbs_limit h st) ?_)
  filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb
  rw [attained_totalAbs h st.1 hb.1 hb.2]
  have dur := sub_le_sub_right hb.2.le t
  have small := close t b ht.1 hb.1 hb.2 (by linarith only [near.1,hb.2])
  have paid := small.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt dur) quarter.le)
  linarith only [upper t b ht.1 hb.1 hb.2, paid, (mul_le_mul_of_nonneg_left dur hK).trans lin]

/-- On a joined motion a linear bound holds for every length b−t
with no dependence on where the interval lies. -/
theorem short_of_joins (h : Run u g s T) (hr : r ∈ Ico s T)
    (lower : ∀ t b, r < t → t < b → b < T → f t b ≤ score u t b)
    (join : Joins u g s T) : Short r T f := by
  obtain ⟨C,nn,bound⟩ := totalAbs_linear_of_joins h join
  intro ε pos
  refine ⟨(ε/(C+1))^2, by positivity, fun t b rt tb bt close => ?_⟩
  have ht : t ∈ Ico s T := ⟨hr.1.trans rt.le,tb.trans bt⟩
  have paid := bound t ht b ⟨tb.le,bt.le⟩
  rw [attained_totalAbs h ht.1 tb bt] at paid
  have root : Real.sqrt (b-t) ≤ ε/(C+1) := Real.sqrt_le_iff.mpr ⟨by positivity,close.le⟩
  have cap : C * Real.sqrt (b-t) ≤ ε := by
    linarith only [(le_div_iff₀ (show 0 < C+1 by positivity)).mp root,Real.sqrt_nonneg (b-t)]
  have lin := mul_le_mul_of_nonneg_right cap (Real.sqrt_nonneg (b-t))
  rw [mul_assoc, Real.mul_self_sqrt (sub_nonneg.mpr tb.le)] at lin
  linarith only [lower t b rt tb bt,paid,lin,mul_nonneg pos.le (Real.sqrt_nonneg (b-t))]

end
end APulso.CutFlow
