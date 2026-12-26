import APulso.Pulse

/-! Directions of horizontal lattice waves with one common frequency. -/

namespace APulso.Modes
open Toromi Toromi.Sobolev

/-- The second velocity component is reserved for the polarization. -/
structure Direction (N : ℕ) where
  k : Lattice
  horizontal : k.2.1 = 0
  length_eq : Sobolev.length k = (N : ℝ)
  pos : 0 < N

/-- A real cosine occupies both signs of its direction. -/
def Separate {N : ℕ} (p q : Direction N) : Prop := p.k ≠ q.k ∧ p.k ≠ -q.k

end APulso.Modes
