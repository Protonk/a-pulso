import APulso.TallyEstimates
import APulso.TallyStripBalance

/-! The retained rows have paid for the earlier data and all forcing
on their history, before the choice of the earlier interval. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

/-- Each member of a retained list. The earliest allowed start is a₀. -/
structure ReadyRow (u g : ℝ → State) (r a₀ t b T σ : ℝ) (p : Lattice) : Prop where
  key : 1 ≤ length p
  heat : 4*σ ≤ Real.exp (-2 * length p^2 * (b-t))
  lost : 0 < loss u t b p
  tiny : ‖(u r).val p‖^2 + rowError u g r T p ≤ σ/1000 * loss u t b p
  low : ‖(u a₀).val p‖^2 ≤ σ*‖(u t).val p‖^2/4

/-- The loss moment on a band before omitting rows high at the earlier date. -/
def lossMoment (u : ℝ → State) (t b : ℝ) (F : Finset Lattice) : ℝ :=
  ∑ p ∈ F, (loss u t b p)^2 / ‖(u t).val p‖^2

variable {u g : ℝ → State} {s r a₀ t b T σ : ℝ} {p : Lattice}

theorem ReadyRow.height (ready : ReadyRow u g r a₀ t b T σ p)
    (run : Run u g s T) (hr : r ∈ Ico s T) (rt : r ≤ t) (tb : t ≤ b)
    (bt : b < T) (small : σ ≤ 1/4) : 0 < ‖(u t).val p‖^2 :=
  (half_pos ready.lost).trans_le (strip_loss_le run hr rt tb bt small ready.lost ready.tiny)

end
end APulso.CutFlow
