import APulso.CutTransfer
import APulso.TallyStripBalance
import APulso.SupplyConvolution

/-! Absolute work budgets on the recorded motion. In an order at i
the transported key is p and the transporting key is i-p. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

/-- An even allowance with a finite squared slope. -/
structure Allowance (V : Lattice → ℝ) : Prop where
  zero : V 0 = 0
  nn : ∀ i, 0 ≤ V i
  even : ∀ i, V (-i) = V i
  slope : Summable (fun i => (length i * V i)^2)

/-- Reserve all the old amplitudes and the force through the horizon. -/
structure Inventory (u g : ℝ → State) (s b₀ T : ℝ) (V : Lattice → ℝ) : Prop
    extends Allowance V where
  second : Summable (fun i => (length i ^ 2 * V i)^2)
  covers : ∀ i, ∀ t ∈ Icc s b₀, ‖(u t).val i‖^2 +
    (∫ z in s..T, ‖(g z).val i‖^2 / length i^2) ≤ V i ^ 2

def mixCost (V : Lattice → ℝ) (v : State) (i : Lattice) :=
  ∑' p, V p * ‖v.val (i-p)‖

def inputCost (V : Lattice → ℝ) (A : ℝ) (k : ℕ) (v : State) (i : Lattice) :=
  4*A*length i*‖v.val i‖*mixCost V v i +
    2*‖v.val i‖*Real.sqrt (k * Brocot.inputSquares v i)

def historyCost (V : Lattice → ℝ) (A : ℝ) (k : ℕ) (v : State) (i : Lattice) :=
  inputCost V A k v i + 2*A*length i*V i*mixCost (fun p => ‖v.val p‖) v i

def Above (V : Lattice → ℝ) (A : ℝ) (v : State) (i : Lattice) : Prop :=
  A * V i < ‖v.val i‖

def Present (V : Lattice → ℝ) (A : ℝ) (v : State) (p i : Lattice) : Prop :=
  Above V A v i ∧ Above V A v p ∧ Above V A v (i-p)

open Classical in
/-- Omit a further list of transported keys at this output. -/
def keptEdge (V : Lattice → ℝ) (A : ℝ) (v : State) (S : Finset Lattice) (p i : Lattice) :=
  if Present V A v p i ∧ p ∉ S then edge v p i else 0

def keptWork (V : Lattice → ℝ) (A : ℝ) (v : State) (S : Finset Lattice) (i : Lattice) :=
  ∑' p, keptEdge V A v S p i

end
end APulso.CutFlow
