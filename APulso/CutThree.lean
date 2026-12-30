import APulso.CutPeakSum
import APulso.CutRate
import APulso.CutHalf

/-! Criteria involving just one row at three dates, with a single common
middle date. Only the endpoint version uses the limiting row values. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set MeasureTheory Filter
open scoped Topology
noncomputable section
variable {u g : ℝ → State} {s T r t b : ℝ}

theorem attained_test (h : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ Short r T (peak u r) := by
  obtain ⟨K,hK,cap⟩ := peak_sandwich h hr
  exact ⟨short_of_joins h hr (fun t b rt tb bt => (cap t b rt tb bt).1), fun test =>
    joins_of_small h (small_of_short h hr hK (fun t b rt tb bt => (cap t b rt tb bt).2) test)⟩

theorem endpoint_test (h : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ Small T (fun t => peakEnd u r t T) := by
  obtain ⟨K,_,cap⟩ := peak_end_sandwich h hr
  rw [totalAbs_criterion h]
  constructor
  · intro small ε he
    filter_upwards [Ioo_mem_nhdsLT hr.2, small ε he] with t ht ok
    rw [totalAbs_eq h ⟨hr.1.trans ht.1.le,ht.2⟩] at ok
    have score_nn : 0 ≤ score u t T := tsum_nonneg (gain_nn u t T)
    linarith only [ok,(cap t ht).1,score_nn]
  intro small ε he
  have hp : 0 < ε/4 := by positivity
  filter_upwards [Ioo_mem_nhdsLT hr.2, small (ε/4) hp, small_linear T K (ε/4) hp]
    with t ht ok lin
  rw [totalAbs_eq h ⟨hr.1.trans ht.1.le,ht.2⟩]
  linarith only [ok,(cap t ht).2,h.gap_nonneg,lin]

theorem peak_same_start (u : ℝ → State) (t b : ℝ) : peak u t t b = 0 := by
  have eq : peakRow u t t b = fun _ => 0 := by
    funext p
    have e : gain u t t p = 0 := by simp [gain]
    exact le_antisymm (max_le ((min_le_left ..).trans ((min_le_left ..).trans e.le)) le_rfl)
      (peakRow_nn ..)
  simp [peak,eq]


/-- Choose one later date at each sufficiently late start. It can be
arbitrarily close if the score is compared to the difference of roots. -/
theorem drop_test (h : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ RootDrop T (peak u r) := by
  obtain ⟨K,hK,cap⟩ := peak_sandwich h hr
  exact ⟨fun join => root_drop_of_after_half (after_half_of_half
    (half_of_short hr.2 ((attained_test h hr).mp join))), fun test =>
    joins_of_small h (small_of_root_drop h hr hK (fun t b rt tb bt => (cap t b rt tb bt).2) test)⟩

theorem later_test (h : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ AfterHalf T (peak u r) :=
  ⟨fun join => after_half_of_half (half_of_short hr.2 ((attained_test h hr).mp join)),
    fun test => (drop_test h hr).mpr (root_drop_of_after_half test)⟩

theorem midpoint_test (h : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ Small T (fun t => peak u r t ((T+t)/2)) :=
  ⟨fun join => half_of_short hr.2 ((attained_test h hr).mp join),
    fun test => (later_test h hr).mpr (after_half_of_half test)⟩

end
end APulso.CutFlow
