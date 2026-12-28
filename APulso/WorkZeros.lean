import APulso.TimeInterior
import APulso.QuietWork
import Mathlib.Topology.Compactness.Lindelof

/-! One row has either identically zero work or locally isolated zeros.
The union of the exceptional dates over all rows is countable. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.Lifetime Set Filter Topology
noncomputable section

variable {a : State} {H b r s : ℝ} {k : Lattice}

private theorem zero_to_launch (live : Ico 0 H ⊆ (flowPrefix a).attained)
    (zero : ∀ t ∈ Ioo 0 H, rowWork (PeriodicIVP.flow.value a t) k = 0) :
    ∀ t ∈ Ico 0 H, rowWork (PeriodicIVP.flow.value a t) k = 0 := by
  intro t ht
  obtain ⟨T,lo,hi⟩ := exists_between ht.2
  have pos := ht.1.trans_lt lo
  have h : EqOn (fun x => rowWork (PeriodicIVP.flow.value a x) k) (fun _ => 0) (Ioo 0 T) :=
    fun _ hx => zero _ ⟨hx.1,hx.2.trans hi⟩
  have cont := work_continuousOn (live (show T ∈ Ico 0 H from ⟨pos.le,hi⟩)) k
  exact h.of_subset_closure cont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo pos.ne]) ⟨ht.1,lo.le⟩

/-- A zero at a date chosen off all the boundaries determines this row's
work on the whole interval, including its initial value by continuity. -/
theorem InteriorZeros.work_history (zeros : InteriorZeros a s)
    (live : Ico 0 H ⊆ (flowPrefix a).attained) (hs : s ∈ Ioo 0 H)
    (z : rowWork (PeriodicIVP.flow.value a s) k = 0) :
    ∀ t ∈ Ico 0 H, rowWork (PeriodicIVP.flow.value a t) k = 0 := by
  have eq := (work_analytic live k).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0:ℝ))) isPreconnected_Ioo hs (zeros k z)
  exact zero_to_launch live (fun _ h => eq h)

private theorem work_codiscrete (live : Ico 0 H ⊆ (flowPrefix a).attained)
    (hr : r ∈ Ico 0 H) (nz : rowWork (PeriodicIVP.flow.value a r) k ≠ 0) :
    {t | rowWork (PeriodicIVP.flow.value a t) k = 0}ᶜ ∈ codiscreteWithin (Ioo 0 H) := by
  have exists_ne : ∃ x ∈ Ioo 0 H, rowWork (PeriodicIVP.flow.value a x) k ≠ 0 := by
    by_contra! h
    exact nz (zero_to_launch live h r hr)
  obtain ⟨x,hx,h⟩ := exists_ne
  exact (work_analytic live k).preimage_zero_mem_codiscreteWithin h hx
    (isConnected_Ioo (hr.1.trans_lt hr.2))

/-- Fixed row, fixed compact set away from launch and the possible stop. -/
theorem finite_work_zeros (live : Ico 0 H ⊆ (flowPrefix a).attained)
    (hr : r ∈ Ico 0 H) (nz : rowWork (PeriodicIVP.flow.value a r) k ≠ 0)
    {K : Set ℝ} (compact : IsCompact K) (inside : K ⊆ Ioo 0 H) :
    {t ∈ K | rowWork (PeriodicIVP.flow.value a t) k = 0}.Finite := by
  have h := compact.finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono inside (work_codiscrete live hr nz))
  exact h.subset fun _ hx => ⟨hx.1,fun contra => contra hx.2⟩

/-- A single countable exceptional set suffices for every signed row. -/
theorem countable_work_exceptions (live : Ico 0 H ⊆ (flowPrefix a).attained) :
    {t ∈ Ioo 0 H | ∃ k, rowWork (PeriodicIVP.flow.value a t) k = 0 ∧
      ∃ r ∈ Ico 0 H, rowWork (PeriodicIVP.flow.value a r) k ≠ 0}.Countable := by
  let E (k : Lattice) := {t ∈ Ioo 0 H | rowWork (PeriodicIVP.flow.value a t) k = 0 ∧
    ∃ r ∈ Ico 0 H, rowWork (PeriodicIVP.flow.value a r) k ≠ 0}
  have count (k : Lattice) : (E k).Countable := by
    rcases (E k).eq_empty_or_nonempty with e|⟨_,_,_,r,hr,nz⟩
    · rw [e]
      exact countable_empty
    have d := isDiscrete_of_codiscreteWithin (work_codiscrete live hr nz)
    have c := IsLindelof.countable_of_isDiscrete IsLindelof.of_coe d
    apply Set.Countable.mono _ c
    intro t ht
    exact ⟨ht.2.1,ht.1⟩
  refine (countable_iUnion count).mono ?_
  rintro t ⟨ht,k,h⟩
  exact mem_iUnion.mpr ⟨k,ht,h⟩

theorem no_quiet_after_growth (live : Ico 0 H ⊆ (flowPrefix a).attained)
    (hb : 0 ≤ b) (hs : s < H) (k : Lattice) : ¬ QuietAfterGrowth a b s k := by
  intro h
  obtain ⟨r,hr,up⟩ := h.1
  have lo := hb.trans hr.1
  have eq := (work_analytic live k).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0:ℝ))) isPreconnected_Ioo
    (show s ∈ Ioo 0 H from ⟨lo.trans_lt hr.2,hs⟩) (h.2.mono fun _ d => d.1)
  have z := zero_to_launch live (k := k) (fun _ hx => eq hx) r ⟨lo,hr.2.trans hs⟩
  rw [gain,z] at up
  exact (not_lt_of_ge (sub_nonpos.mpr (by positivity))) up

end
end APulso.Brocot
