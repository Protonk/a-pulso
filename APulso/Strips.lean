import APulso.Slice

/-! A finite horizontal cosine series preserves each longitudinal
frequency. Within a frequency strip, transverse transport can move
by any one of the carrier frequencies. -/

namespace APulso.Slice
open Set
noncomputable section

variable {ι : Type} [Fintype ι]

/-- All transverse rows, including those between multiples of the
carrier frequencies. Each cosine has amplitude 2b at switch-off. -/
structure Strip (z : ℤ → ℝ → ℂ) (q : ι → ℕ) (K b H : ℝ) : Prop where
  cont : ∀ j, ContinuousOn (z j) (Icc 0 H)
  bounded : ∃ M : ℝ, ∀ j, ∀ t ∈ Icc 0 H, ‖z j t‖ ≤ M
  law : ∀ j, ∀ t ∈ Ico 0 H, HasDerivWithinAt (z j)
    ((-(K^2+(j:ℝ)^2)) • z j t +
      (-Complex.I * (K:ℂ) * (b:ℂ)) * ∑ i : ι,
        (Real.exp (-((q i : ℝ)^2 * t)) : ℂ) *
          (z (j - q i) t + z (j + q i) t))
    (Ici t) t

end
end APulso.Slice
