import APulso.RelayRoots
import APulso.SupplyBound

/-! The squared homogeneous H³ᐟ² norm on the omitted rows. -/

namespace APulso.RelayFirst
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.Lifetime SupplyBound
open scoped Classical
noncomputable section

def Zout (x : State) (P : Set Lattice) :=
  ∑' k, length k ^ 3 * missing x P k ^ 2

theorem Zout_nn (x : State) (P : Set Lattice) : 0 ≤ Zout x P :=
  tsum_nonneg fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)

theorem Zout_sum (x : State) (P : Set Lattice) :
    HasSum (fun k => length k ^ 3 * missing x P k ^ 2) (Zout x P) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)) ?_
    (RelayRoots.Z_sum x).summable
  intro k
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  unfold missing
  split <;> simp

end
end APulso.RelayFirst
