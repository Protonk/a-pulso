import APulso.Crossing

/-! Fourier data that make a vertical field detectable along the
transported diagonal. The longitudinal harmonics are ±1. -/

namespace APulso.Thread
open Toromi.Sobolev Toromi.SuccessorProcedure Nine

structure Shape (v : State) : Prop where
  off : ∀ k : Lattice, k.2.2 ≠ 0 ∨ (k.1 ≠ 1 ∧ k.1 ≠ -1) → v.val k 2 = 0
  even : ∀ m : ℤ, row v m = row v (-m)
  parity : ∀ m : ℤ, row v m = (-1 : ℂ)^m * star (row v m)

end APulso.Thread
