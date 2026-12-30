import APulso.LineSigns

/-! The signed transfer from p to q and the net transfer out of
a finite set. The factor two is the one in the squared row equation. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Filter
open scoped InnerProductSpace Topology
noncomputable section

def out (v : State) (F : Finset Lattice) := -(∑ p ∈ F, LineWork.work v p)

def edge (v : State) (p q : Lattice) := 2 * inner ℝ (v.val q) (Brocot.incoming v q p)

/-- Exhaustion at one attained date. -/
theorem at_state (v : State) : Tendsto (out v) atTop (𝓝 0) := by
  have h : Tendsto (fun F : Finset Lattice => ∑ p ∈ F, LineWork.work v p) atTop (𝓝 0) :=
    LineWork.balance v
  unfold out
  simpa only [neg_zero] using h.neg

end
end APulso.CutFlow
