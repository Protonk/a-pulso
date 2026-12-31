import APulso.CutSelectedEnergy
import APulso.CutSelectedScore
import APulso.BalancedDates

/-! A choice of dates for the rows in §§1.42.4–5. The excess has
the common-date limit exactly when the assembled squares have
the closing energy. This does not assert a common velocity. -/

namespace APulso.CutFlow
open TerminalRows Filter Set
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s r T : ℝ} {y : ℝ → Lattice → ℝ}

/-- The separate reading tends to the original gap precisely when
the total of the selected squares tends to the closing energy. -/
theorem selectedExtra_iff_energy (h : Run u g s T) (hr : r ∈ Ico s T) (dates : ∀ᶠ t in 𝓝[<] T, ∀ p, y t p ∈ Ico t T)
    (sm : ∀ᶠ t in 𝓝[<] T, Summable (fun p => ‖(u (y t p)).val p‖^2)) :
    Tendsto (fun t => ∑' p, selectedExtra u r T (y t) p) (𝓝[<] T) (𝓝 (TerminalMass.gap u g s T)) ↔
      Tendsto (fun t => ∑' p, ‖(u (y t p)).val p‖^2) (𝓝[<] T)
        (𝓝 (TerminalMass.closing u g s T)) := by
  obtain ⟨hy, late⟩ := selected_dates hr.2 dates
  have hs := (selected_dates h.lt dates).1
  have work := (hs.and sm).mono fun _ hz => (selected_summable_iff h hz.1).mpr hz.2
  exact (selectedExtra_limit_iff h hr hy late work).trans (selected_energy_limit_iff h hs late work)

/-- The extra score is summable exactly for finite assembled energy. -/
theorem selectedExtra_summable_iff_energy (h : Run u g s T) (hr : r ∈ Ico s T)
    {date : Lattice → ℝ} (hy : ∀ p, date p ∈ Ico r T) :
    Summable (selectedExtra u r T date) ↔ Summable (fun p => ‖(u (date p)).val p‖ ^ 2) :=
  (selectedExtra_summable_iff h hr hy).trans
    (selected_summable_iff h fun p => ⟨hr.1.trans (hy p).1, (hy p).2⟩)

/-- Moving two entries of the signed list in §1.42.5 can preserve
its total exactly. No energy or overlap estimate is used here. -/
theorem outWork_compensate (h : Run u g s T) {t b : ℝ}
    (ht : t ∈ Ico s T) (hb : b ∈ Ico t T)
    (change : outWork u t T ≠ outWork u b T) :
    ∃ p q : Lattice, p ≠ q ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ η ∈ Ioc 0 ε,
      ∃ date : Lattice → ℝ, date p ∈ Ioc t b ∧ date q ∈ Ioc t b ∧
        (∀ j, j ≠ p → j ≠ q → date j = t) ∧
        outWork u (date p) T p = outWork u t T p + η ∧
        outWork u (date q) T q = outWork u t T q - η ∧
        HasSum (fun j => outWork u (date j) T j) (TerminalMass.gap u g s T) := by
  refine BalancedDates.compensate (f := fun v => outWork u v T) hb.1 ?_
    (rows h ht) (rows h ⟨ht.1.trans hb.1,hb.2⟩) change
  intro p
  have c := intervalIntegral.continuousOn_primitive_interval' (integrable h ht {p}) right_mem_uIcc
  rw [uIcc_of_le ht.2.le] at c
  apply (c.neg.mono (Icc_subset_Icc_right hb.2.le)).congr
  intro v _
  exact intervalIntegral.integral_symm _ _

end
end APulso.CutFlow
