import APulso.Slice

/-! Keep one unit frequency fixed. The other frequencies separate
from it as the positive integer L grows. -/

namespace APulso.Slice
open Set
noncomputable section

variable {m : ℕ}

/-- The base frequency is indexed by none. -/
def tone (L : ℕ) : Option (Fin m) → ℕ
  | none => 1
  | some i => (i.val + 1) * L

/-- The vertical rows at longitudinal frequency one, in a horizontal
wind made of cosines of amplitude 2b at the indicated frequencies. -/
structure Cluster (z : ℤ → ℝ → ℂ) (m L : ℕ) (b H : ℝ) : Prop where
  cont : ∀ j, ContinuousOn (z j) (Icc 0 H)
  law : ∀ j, ∀ t ∈ Ico 0 H, HasDerivWithinAt (z j)
    (((-(1+(j:ℝ)^2)) : ℝ) • z j t +
      (-Complex.I * (b:ℂ)) * ∑ i : Option (Fin m),
        (Real.exp (-((tone L i : ℝ)^2 * t)) : ℂ) *
          (z (j - tone L i) t + z (j + tone L i) t))
    (Ici t) t

end
end APulso.Slice
