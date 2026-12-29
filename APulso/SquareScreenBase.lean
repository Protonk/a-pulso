import APulso.SquareShort
import APulso.SquareErrors
import APulso.SquareRepair

/-! Screen the original graph at one date before repairing its incident
sums. The reference sum S in the four tests stays fixed at that date.
The coefficients in the last test move with the arc. -/

namespace APulso.SquareScreen
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime RelayOrders RelayPositive RelayRoots RelayInterval Finset
open scoped Classical
noncomputable section

/-- Both lower cutoffs and the upper cutoff concern the longest key.
The final test bounds the price of replacing each of the three rows. -/
def tests (x : State) (S N a b κ ε : ℝ) (e : Order) : Prop :=
  N < longest e ∧ a * S^((2:ℝ)/7) < longest e ∧ longest e < b * S^((4:ℝ)/7) ∧
    κ * S * SquareErrors.weight x e < ε * c x e

/-- Four successive removals, measured as fractions of the original sum.
The starting local constant is 10K so that the repair leaves K. -/
def cost (K N a E W κ ε : ℝ) : ℝ :=
  26*N^2 / (10*K) + Real.sqrt 26 * a^((7:ℝ)/2) * E^((3:ℝ)/2) + W + κ*(234*E)/ε

/-- The contribution bound required only of the long splits. -/
def LongBound (x : State) (G : Finset Order) (b W : ℝ) : Prop :=
  ∀ F ⊆ G, (∀ e ∈ F, b * (∑ f ∈ G, c x f)^((4:ℝ)/7) ≤ longest e) →
    (∑ e ∈ F, c x e) ≤ W * ∑ f ∈ G, c x f

end
end APulso.SquareScreen
