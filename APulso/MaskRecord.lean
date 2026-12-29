import APulso.CancellationRecord
import APulso.MaskedCoast

/-! Freeze any menu of masks at a release. Along the actual, unmasked
coast the least cost of cancelling a row throughout a positive interval
dominates the release price. It occurs in every later open subinterval. -/

namespace APulso.MaskRecord
open Toromi Toromi.Sobolev Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter Topology CancellationRecord MaskedCoast
noncomputable section

variable {ι : Type*} {a : State} {k : Lattice} {S : ι → Set Lattice}
  {cost : ι → ℕ} {L : ℕ} {J : Set ℝ}

/-- Positive attained dates, excluding a possible finite stop. -/
def dates (a : State) := Ioi 0 ∩ (flowPrefix a).attained

/-- Only the observation is masked. The velocity follows the original coast. -/
def family (a : State) (k : Lattice) (S : ι → Set Lattice) (i : ι) (t : ℝ) :=
  mask (S i) (PeriodicIVP.flow.value a t) k

private theorem connected (a : State) : IsPreconnected (dates a) := by
  have conn : (dates a).OrdConnected := by
    refine ⟨fun _ hx _ hy _ ht => ⟨lt_of_lt_of_le hx.1 ht.1, ?_⟩⟩
    exact (exactWeight a).live_prefix (hx.2.1.trans ht.1) ht.2 hy.2
  exact conn.isPreconnected

private theorem dense (a : State) : (flowPrefix a).attained ⊆ closure (dates a) := by
  intro t ht
  cases life : PeriodicIVP.flow.limit a with
  | none =>
    have sub : Ioi 0 ⊆ dates a := fun _ h => ⟨h, h.le, by simp [before, life]⟩
    exact closure_mono sub (by rw [closure_Ioi]; exact ht.1)
  | some H =>
    have pos := (flowPrefix a).zero_mem.2 _ life
    have sub : Ioo 0 H ⊆ dates a :=
      fun _ h => ⟨h.1, h.1.le, by simp [before, life, h.2]⟩
    exact closure_mono sub (by rw [closure_Ioo pos.ne]; exact ⟨ht.1, (ht.2 _ life).le⟩)

private theorem analytic_family (a : State) (k : Lattice) (S : ι → Set Lattice) (i : ι) :
    AnalyticOnNhd ℝ (family a k S i) (dates a) := analytic_live a (S i) k

/-- Any persistent cancellation must already hold at release, where
continuity is enough and analyticity is not required. -/
theorem at_release {i : ι} (hi : i ∈ record (family a k S) (dates a)) :
    mask (S i) a k = 0 := by
  have eq : EqOn (family a k S i) 0 (dates a) := hi
  have all := eq.of_subset_closure (continuous_live a (S i) k) continuousOn_const
    inter_subset_right (dense a)
  simpa only [family, PeriodicIVP.flow.initial, Pi.zero_apply] using
    all (flowPrefix a).zero_mem

theorem feasible (a : State) (k : Lattice) (erase : ∃ i, S i = ∅) :
    (record (family a k S) (dates a)).Nonempty := by
  obtain ⟨i, empty⟩ := erase
  exact ⟨i, fun _ _ => by simp [family, empty, mask]⟩

theorem release_le (cost : ι → ℕ) (a : State) (k : Lattice) (erase : ∃ i, S i = ∅) :
    price cost {i | mask (S i) a k = 0} ≤ price cost (record (family a k S) (dates a)) := by
  obtain ⟨i, hi, eq⟩ := (price_spec cost (feasible a k erase)).1
  exact (Nat.sInf_le (mem_image_of_mem cost (show i ∈ {i | mask (S i) a k = 0}
    from at_release hi))).trans_eq eq

theorem record_gt (erase : ∃ i, S i = ∅)
    (survive : ∀ i, cost i ≤ L → mask (S i) a k ≠ 0) :
    L < price cost (record (family a k S) (dates a)) := by
  obtain ⟨i, hi, eq⟩ := (price_spec cost (feasible a k erase)).1
  rw [← eq]
  exact lt_of_not_ge fun le => survive i le (at_release hi)

/-- Even a countable menu has a date in each open subinterval of the
actual coast when every choice of cost at most L fails simultaneously. -/
theorem price_gt_somewhere [Countable ι] (erase : ∃ i, S i = ∅)
    (survive : ∀ i, cost i ≤ L → mask (S i) a k ≠ 0)
    (sub : J ⊆ dates a) (op : IsOpen J) (ne : J.Nonempty) :
    ∃ t ∈ J, L < price cost (instant (family a k S) t) := by
  have high := greatest_price (connected a) (analytic_family a k S) cost
    (feasible a k erase) sub op ne
  obtain ⟨t, ht, eq⟩ := high.1
  exact ⟨t, ht, lt_of_lt_of_eq (record_gt erase survive) eq.symm⟩

/-- For finitely many choices all exceptional dates are locally isolated
on the positive attained interval. -/
theorem price_gt_generically [Finite ι] (erase : ∃ i, S i = ∅)
    (survive : ∀ i, cost i ≤ L → mask (S i) a k ≠ 0) :
    ∀ᶠ t in codiscreteWithin (dates a), L < price cost (instant (family a k S) t) := by
  filter_upwards [generic_price (connected a) (analytic_family a k S) cost] with t eq
  exact lt_of_lt_of_eq (record_gt erase survive) eq.symm

end
end APulso.MaskRecord
