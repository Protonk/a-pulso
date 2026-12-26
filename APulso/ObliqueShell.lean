import APulso.Directions

/-! Separate the frequencies of different hidden waves even after
shifting one member of a pair by a fixed low frequency. -/

namespace APulso.Modes
open Toromi.Sobolev

/-- The shift has a component along the velocity and a component across it. -/
def shift : Lattice := (1, 1, 0)

/-- The lower bound on the first coordinate controls the tilt of the probe. -/
structure Oblique (N M : ℕ) extends Direction N where
  large : (M : ℤ) ≤ k.1
  posM : 0 < M

variable {N M : ℕ}

theorem abs_first_le_length (k : Lattice) : |(k.1 : ℝ)| ≤ length k := by
  simpa [length, vector] using PiLp.norm_apply_le (vector k) 0

theorem Oblique.first_lower (p : Oblique N M) : (M : ℝ) ≤ p.k.1 := by
  exact_mod_cast p.large

theorem Oblique.first_upper (p : Oblique N M) : (p.k.1 : ℝ) ≤ N :=
  (le_abs_self _).trans ((abs_first_le_length p.k).trans_eq p.length_eq)

/-- Distinct rows are separated before and after the shift. -/
def Oblique.Separate (p q : Oblique N M) : Prop :=
  Modes.Separate p.toDirection q.toDirection ∧
  (M : ℝ) ≤ length (q.k + shift - p.k)

theorem Oblique.sum_gap (p q : Oblique N M) :
    (M : ℝ) ≤ length (q.k + shift + p.k) := by
  apply le_trans _ (abs_first_le_length _)
  apply le_trans _ (le_abs_self _)
  simp only [shift, Prod.fst_add, Int.cast_add, Int.cast_one]
  linarith [p.first_lower, q.first_lower, Nat.cast_nonneg (α := ℝ) M]

private def dilate (M : ℕ) (k : Lattice) : Lattice :=
  (2 * (M : ℤ) * k.1, 0, 2 * (M : ℤ) * k.2.2)

private theorem dilate_length (M : ℕ) (p : Direction N) :
    length (dilate M p.k) = ((M * (2 * N) : ℕ) : ℝ) := by
  have eq : vector (dilate M p.k) = (2 * (M : ℝ)) • vector p.k := by
    ext i
    fin_cases i <;> simp [dilate, vector, p.horizontal]
  rw [length, eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← length, p.length_eq]
  push_cast
  ring

private def enlarge (p : Direction N) (pos : 0 < p.k.1) (hM : 0 < M) :
    Oblique (M * (2 * N)) M where
  k := dilate M p.k
  horizontal := rfl
  length_eq := dilate_length M p
  pos := Nat.mul_pos hM (Nat.mul_pos (by decide) p.pos)
  large := by
    change (M : ℤ) ≤ 2 * M * p.k.1
    exact le_trans (by omega : (M : ℤ) ≤ 2 * M)
      (le_mul_of_one_le_right (by positivity) (by omega))
  posM := hM

/-- Distinct integer coordinates become separated by at least 2M. -/
private theorem coord_gap {x y : ℤ} (ne : x ≠ y) (M : ℕ) :
    2 * (M : ℤ) ≤ |2 * (M : ℤ) * y - 2 * (M : ℤ) * x| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ 2 * (M : ℤ) by positivity)]
  apply le_mul_of_one_le_right (by positivity)
  rw [le_abs]
  omega

private theorem abs_third_le_length (k : Lattice) : |(k.2.2 : ℝ)| ≤ length k := by
  simpa [length, vector] using PiLp.norm_apply_le (vector k) 2

private theorem enlarge_separate {p q : Direction N} (hp : 0 < p.k.1) (hq : 0 < q.k.1)
    (h : Separate p q) (hM : 0 < M) :
    Oblique.Separate (enlarge p hp hM) (enlarge q hq hM) := by
  have distinct : p.k.1 ≠ q.k.1 ∨ p.k.2.2 ≠ q.k.2.2 := by
    by_contra! e
    exact h.1 (Prod.ext e.1 (Prod.ext (p.horizontal.trans q.horizontal.symm) e.2))
  constructor
  · change dilate M p.k ≠ dilate M q.k ∧ dilate M p.k ≠ -dilate M q.k
    simp only [Ne, dilate, Prod.mk.injEq, Prod.neg_mk]
    have pos : 0 < 2 * (M : ℤ) * p.k.1 := by positivity
    have pos' : 0 < 2 * (M : ℤ) * q.k.1 := by positivity
    rcases distinct with e | e <;> have := le_abs.mp (coord_gap e M) <;> omega
  · change (M : ℝ) ≤ length (dilate M q.k + shift - dilate M p.k)
    rcases distinct with e | e
    · apply le_trans _ (abs_first_le_length _)
      rw [← Int.cast_abs]
      exact_mod_cast (show (M : ℤ) ≤ |2 * (M : ℤ) * q.k.1 + 1 - 2 * (M : ℤ) * p.k.1| by
        have := le_abs.mp (coord_gap e M)
        rw [le_abs]
        omega)
    · apply le_trans _ (abs_third_le_length _)
      rw [← Int.cast_abs]
      exact_mod_cast (show (M : ℤ) ≤ |2 * (M : ℤ) * q.k.2.2 + 0 - 2 * (M : ℤ) * p.k.2.2| by
        have := le_abs.mp (coord_gap e M)
        rw [le_abs]
        omega)

/-- The shape of the family fixes D once. Any further enlargement M
gives the same number of directions on a shell of radius MD. -/
theorem exists_oblique (n : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, 0 < M → ∃ p : Fin n → Oblique (M * D) M,
      ∀ i j, i ≠ j → Oblique.Separate (p i) (p j) := by
  obtain ⟨N, hN, p, pos, sep⟩ := exists_positive_directions n 1
  refine ⟨2 * N, by omega, fun _ hM => ⟨fun i => enlarge (p i) (pos i) hM, ?_⟩⟩
  exact fun i j ne => enlarge_separate (pos i) (pos j) (sep i j ne) hM

end APulso.Modes
