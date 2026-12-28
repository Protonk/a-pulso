import APulso.RedistributionHistory
import Mathlib.Analysis.Analytic.Uniqueness

/-! The tolerance is chosen after the date. An earlier gain followed by
an interval of exact balance is the remaining exception. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Filter Set Topology
noncomputable section

/-- The same key grew earlier and is now moving by heat in squared
amplitude, while its removal changes production throughout a neighbourhood. -/
def QuietAfterGrowth (a : State) (b s : ℝ) (k : Lattice) : Prop :=
  let w := PeriodicIVP.flow.value a
  (∃ r ∈ Ico b s, 0 < gain (w r) k) ∧
  ∀ᶠ t in 𝓝 s, rowWork (w t) k = 0 ∧ redistribution (w t) k ≠ 0

variable {a : State} {b s H L : ℝ} {k : Lattice}

theorem QuietAfterGrowth.shrinks (h : QuietAfterGrowth a b s k) :
    ∀ᶠ t in 𝓝 s, gain (PeriodicIVP.flow.value a t) k < 0 :=
  h.2.mono fun _ d => shrinks_of_zero_work d.2 d.1

theorem QuietAfterGrowth.not_analytic (h : QuietAfterGrowth a b s k)
    (hb : 0 < b) (hs : s < H) :
    ¬ AnalyticOnNhd ℝ (fun t => rowWork (PeriodicIVP.flow.value a t) k) (Ioo 0 H) := by
  intro an
  obtain ⟨r,hr,up⟩ := h.1
  have lo := hb.trans_le hr.1
  have z := an.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0:ℝ))) isPreconnected_Ioo
    (show s ∈ Ioo 0 H from ⟨lo.trans hr.2,hs⟩) (h.2.mono fun _ d => d.1)
  have zero : rowWork (PeriodicIVP.flow.value a r) k = 0 := z ⟨lo,hr.2.trans hs⟩
  rw [gain,zero] at up
  exact (not_lt_of_ge (sub_nonpos.mpr (by positivity))) up

open scoped Classical in
def quietTotal (u : State) (S : Set Lattice) (c : Lattice → ℝ) (δ : ℝ) :=
  ∑' k, if k ∈ S ∧ |rowWork u k| ≤ δ * c k then |redistribution u k| else 0

open scoped Classical in
theorem quietTotal_limit (u : State) (S : Set Lattice) (c : Lattice → ℝ)
    (hc : ∀ k, 0 ≤ c k) :
    Tendsto (quietTotal u S c) (𝓝[>] 0) (𝓝 (quietTotal u S c 0)) := by
  unfold quietTotal
  refine tendsto_tsum_of_dominated_convergence (redistribution_sum u).summable.abs ?_ ?_
  · intro k
    apply tendsto_const_nhds.congr'
    by_cases z : rowWork u k = 0
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp [z,mul_nonneg (le_of_lt (show 0 < δ from hδ)) (hc k)]
    have pos := abs_pos.mpr z
    have f : Tendsto (fun δ : ℝ => δ * c k) (𝓝[>] 0) (𝓝 0) := by
      have atZero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using atZero.mul_const (c k)
    filter_upwards [f.eventually_lt_const pos] with δ h
    simp [not_le.mpr h,not_le.mpr pos]
  · exact Eventually.of_forall fun _ _ => by split <;> simp

open scoped Classical in
private theorem quiet_bound (hb : 0 ≤ b) (bs : b < s) (hs : s < H)
    (stop : PeriodicIVP.flow.limit a = some H)
    (live : s ∈ (flowPrefix a).attained) (zeros : InteriorZeros a s)
    {N : ℕ} (hn : 1 ≤ N) (S : Set Lattice) (ordinary : ∀ k ∈ S, ¬ QuietAfterGrowth a b s k)
    (c : Lattice → ℝ) :
    let w := PeriodicIVP.flow.value a
    quietTotal (w s) S c 0 ≤ absoluteRedistribution (w s) (coveredKeys (w s) (w b) N ∅) := by
  let w := PeriodicIVP.flow.value a
  let C := coveredKeys (w s) (w b) N ∅
  have sum := (redistribution_sum (w s)).summable.abs
  have bound (k : Lattice) :
      (if k ∈ S ∧ |rowWork (w s) k| ≤ 0 * c k then |redistribution (w s) k| else 0) ≤
        C.indicator (fun k => |redistribution (w s) k|) k := by
    by_cases inside : k ∈ C
    · rw [indicator_of_mem inside]
      split <;> simp
    rw [indicator_of_notMem inside]
    split
    · rename_i h
      have z := abs_nonpos_iff.mp (by simpa using h.2 : |rowWork (w s) k| ≤ 0)
      by_cases eq : redistribution (w s) k = 0
      · simp [eq]
      apply False.elim (ordinary k h.1 _)
      have large := lt_of_not_ge (not_or.mp inside).2
      have big := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ N by exact_mod_cast hn)
      refine ⟨grew_before hb bs.le live k
        ((le_mul_of_one_le_left (norm_nonneg _) big).trans_lt large), (zeros k z).and ?_⟩
      obtain ⟨T,st,th⟩ := exists_between hs
      have lo := hb.trans_lt bs
      have last := ((endpoint_iff a H).mp stop).2.1
        (show T ∈ Ico 0 H from ⟨(lo.trans st).le,th⟩)
      have cont := (redistribution_continuousOn (Arc.of_coast last).regular k).continuousAt
        (Icc_mem_nhds lo st)
      exact cont.eventually (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℝ)))
        |>.mem_nhds eq)
    exact le_rfl
  change quietTotal (w s) S c 0 ≤ ∑' k : C, |redistribution (w s) k|
  rw [_root_.tsum_subtype C (fun k => |redistribution (w s) k|)]
  apply Summable.tsum_le_tsum bound _ (sum.indicator C)
  exact Summable.of_nonneg_of_le (fun _ => by split <;> simp) bound (sum.indicator C)

/-- No common positive tolerance across dates is asserted. Even the scale
against which to test work may be chosen after seeing the state. -/
theorem late_small_work (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ioo (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b < s ∧ InteriorZeros a s ∧
      let u := PeriodicIVP.flow.value a s
      slopeSize u < (N:ℝ)/16384 ∧ (N:ℝ) * (1 + slopeSize u) < production u - loss u ∧
      ∀ (S : Set Lattice), (∀ k ∈ S, ¬ QuietAfterGrowth a b s k) →
      ∀ c : Lattice → ℝ, (∀ k, 0 ≤ c k) →
        ∀ᶠ δ in 𝓝[>] (0:ℝ), 2 * L * quietTotal u S c δ < 6 * production u := by
  filter_upwards [late_redistribution_history stop hb hL,eventually_ge_atTop 4] with n h hn
  obtain ⟨s,hs,live,bs,zeros,cap,rise,all⟩ := h
  refine ⟨s,hs,live,bs,zeros,cap,rise,?_⟩
  intro S ordinary c hc
  have bound := quiet_bound hb.1 bs (hs.2.trans (span H hn).2.1) stop live zeros
    (N := n) (by omega) S ordinary c
  have small := (all ∅ (by simp)).1
  apply ((quietTotal_limit _ S c hc).const_mul (2 * L)).eventually_lt_const
  exact (mul_le_mul_of_nonneg_left bound (by linarith)).trans_lt small

end
end APulso.Brocot
