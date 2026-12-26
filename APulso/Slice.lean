import APulso.Crossing

/-! The vertical Fourier rows that can feed one transverse mean. At a
fixed longitudinal frequency K, transport by a horizontal cosine of
frequency N connects precisely neighboring rows in this sequence. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Set
open scoped InnerProductSpace
noncomputable section

def factor (K N b t : ℝ) : ℂ :=
  -Complex.I * ((K * (b * Real.exp (-(N^2 * t))) : ℝ) : ℂ) / 2

/-- Damped rows with no further forcing. -/
structure Chain (z : ℤ → ℝ → ℂ) (K N b H : ℝ) : Prop where
  cont : ∀ j, ContinuousOn (z j) (Icc 0 H)
  law : ∀ j, ∀ t ∈ Ico 0 H, HasDerivWithinAt (z j)
    ((-(K^2+((j:ℝ)*N)^2)) • z j t + factor K N b t * (z (j-1) t + z (j+1) t))
    (Ici t) t

/-- The part symmetric in y. At zero this counts the central row twice. -/
def pair (z : ℤ → ℝ → ℂ) (j : ℤ) (t : ℝ) : ℂ := z j t + z (-j) t

def key (K N : ℕ) (j : ℤ) : Lattice := (K, j*N, 0)

def rows (K N : ℕ) (u : ℝ → State) (j : ℤ) (t : ℝ) : ℂ :=
  (u t).val (key K N j) 2

def horizontal {N : ℕ} (hn : 0 < N) : Wave.Mode where
  k := (0,N,0)
  nz := by simp [hn.ne']
  v := WithLp.toLp 2 ![(1 : ℂ), 0, 0]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [freq, PiLp.inner_apply, Fin.sum_univ_three]

def wind {N : ℕ} (hn : 0 < N) (b : ℝ) : State :=
  Wave.cosine (horizontal hn) b

end
end APulso.Slice
