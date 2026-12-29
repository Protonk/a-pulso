import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The first cubic contribution at (5,0) on the rescaled cover.
The inner pair is unordered, and the remaining input is distinguished.
Each pair coefficient includes both transport orders. -/

namespace APulso.CoverCubic
open Finset
noncomputable section

abbrev Key := ℤ × ℤ

def sq (a : Key) := a.1 ^ 2 + a.2 ^ 2

def rest (p : Key × Key) : Key := (5,0) - (p.1 + p.2)

/-- Decay rates from the three inputs and from the intermediate output. -/
def d (p : Key × Key) := sq p.1 + sq p.2 + sq (rest p)

def e (p : Key × Key) := sq (p.1 + p.2) + sq (rest p)

theorem e_ge (p : Key × Key) : 13 ≤ e p := by
  have h : 25 ≤ 2 * e p := by
    simp only [e, sq, rest, Prod.fst_sub, Prod.snd_sub]
    linarith only [sq_nonneg (2 * (p.1 + p.2).1 - 5), sq_nonneg (p.1 + p.2).2]
  omega

def numerator (a b : Key) := (a.1 * b.2 - a.2 * b.1) * (sq b - sq a)

def pair (a b : Key) : ℝ := numerator a b / (sq (a + b) : ℝ)

/-- For velocities i Ja and i Jb, the coefficient of i J(a+b) after
transport from a to b and projection onto the transverse line. -/
def ordered (a b : Key) : ℝ :=
  ((a.1 * b.2 - a.2 * b.1) * (b.1 * (a+b).1 + b.2 * (a+b).2) : ℤ) /
    (sq (a + b) : ℝ)

theorem pair_eq (a b : Key) : pair a b = ordered a b + ordered b a := by
  rw [pair, ordered, ordered, add_comm b a, ← add_div, ← Int.cast_add]
  congr 2
  simp only [numerator, sq, Prod.fst_add, Prod.snd_add]
  ring

theorem pair_swap (a b : Key) : pair a b = pair b a := by
  rw [pair_eq, pair_eq, add_comm]

def box : Finset Key := Icc 1 3 ×ˢ Icc (-1) 1

private theorem in_box {a b c : Key} (h : a + b + c = (5,0))
    (small : sq a + sq b + sq c < 13) : a ∈ box := by
  have hc : c = (5,0) - (a+b) := eq_sub_of_add_eq' h
  subst c
  have le : sq a + sq b + sq ((5,0) - (a+b)) ≤ 12 := by omega
  simp only [sq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at le
  have bound : (3*a.1-5)^2 + 6*a.2^2 ≤ 22 := by
    linarith only [le, sq_nonneg (a.1+2*b.1-5), sq_nonneg b.2, sq_nonneg (a.2+b.2)]
  rw [box, mem_product, mem_Icc, mem_Icc]
  constructor
  · constructor
    · by_contra! h
      linarith only [bound, show a.1 ≤ 0 by omega, sq_nonneg a.1, sq_nonneg a.2]
    · by_contra! h
      linarith only [bound, show 4 ≤ a.1 by omega, sq_nonneg (a.1-4), sq_nonneg a.2]
  · constructor
    · by_contra! h
      linarith only [bound, show a.2 ≤ -2 by omega, sq_nonneg (a.2+2), sq_nonneg (3*a.1-5)]
    · by_contra! h
      linarith only [bound, show 2 ≤ a.2 by omega, sq_nonneg (a.2-2), sq_nonneg (3*a.1-5)]

abbrev before (a b : Key) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

/-- All potentially nonzero contributions below the two-input threshold. -/
def low : Finset (Key × Key) := (box ×ˢ box).filter fun p =>
  before p.1 p.2 ∧ d p < 13 ∧ numerator p.1 p.2 ≠ 0 ∧ numerator (p.1+p.2) (rest p) ≠ 0

theorem mem_low (p : Key × Key) :
    p ∈ low ↔ before p.1 p.2 ∧ d p < 13 ∧
      numerator p.1 p.2 ≠ 0 ∧ numerator (p.1+p.2) (rest p) ≠ 0 := by
  rw [low, mem_filter, mem_product]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have sum : p.1 + p.2 + rest p = (5,0) := add_sub_cancel ..
  exact ⟨in_box sum h.2.1, in_box (b := p.1) (c := rest p) (by rw [add_comm p.2, sum])
    (by rw [add_comm (sq p.2)]; exact h.2.1)⟩

theorem low_pairs : low = {
    ((1,-1),(2,0)), ((1,0),(2,-1)), ((1,0),(2,1)),
    ((1,1),(2,0)), ((2,-1),(2,0)), ((2,0),(2,1))} := by
  decide

theorem low_rate {p : Key × Key} (h : p ∈ low) : d p = 11 := by
  simp only [low_pairs, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Scalar multiplying the slower exponential in the cubic response. -/
def weight (p : Key × Key) :=
  pair p.1 p.2 * pair (p.1 + p.2) (rest p) / ((e p - d p : ℤ) : ℝ)

theorem weights :
    weight ((1,0),(2,-1)) = 1/10 ∧ weight ((1,0),(2,1)) = 1/10 ∧
    weight ((1,-1),(2,0)) = -1/10 ∧ weight ((1,1),(2,0)) = -1/10 ∧
    weight ((2,-1),(2,0)) = 3/68 ∧ weight ((2,0),(2,1)) = 3/68 := by
  norm_num [weight, pair, numerator, d, e, rest, sq]

def term (p : Key × Key) (X : ℤ → ℝ) :=
  weight p * X (sq p.1) * X (sq p.2) * X (sq (rest p))

theorem nonzero_mem {p : Key × Key} {X : ℤ → ℝ} (order : before p.1 p.2)
    (small : d p < 13) (active : term p X ≠ 0) : p ∈ low := by
  rw [mem_low]
  refine ⟨order, small, ?_, ?_⟩ <;> intro h <;> exact active (by simp [term, weight, pair, h])

theorem coefficient (X : ℤ → ℝ) :
    ∑ p ∈ low, term p X = X 5 * (34 * X 1 * X 5 - 19 * X 2 * X 4) / 170 := by
  rw [low_pairs]
  obtain ⟨w₁,w₂,w₃,w₄,w₅,w₆⟩ := weights
  norm_num [sum_insert, term, w₁, w₂, w₃, w₄, w₅, w₆, rest, sq]
  ring

theorem positive (X : ℤ → ℝ) (h0 : 0 < X 0)
    (bounds : ∀ j : ℤ, 1 ≤ j → j ≤ 5 → (1 - (j : ℝ)/20) * X 0 ≤ X j ∧ X j ≤ X 0) :
    0 < ∑ p ∈ low, term p X := by
  have h1 := bounds 1 (by decide) (by decide)
  have h2 := bounds 2 (by decide) (by decide)
  have h4 := bounds 4 (by decide) (by decide)
  have h5 := bounds 5 (by decide) (by decide)
  norm_num at h1 h2 h4 h5
  have lo := mul_le_mul h1.1 h5.1 (by linarith only [h0]) (by linarith only [h0, h1.1])
  have hi := mul_le_mul h2.2 h4.2 (by linarith only [h0, h4.1]) h0.le
  rw [coefficient]
  apply div_pos (mul_pos (by linarith only [h0, h5.1]) _) (by norm_num)
  linarith only [lo, hi, sq_pos_of_pos h0]

end
end APulso.CoverCubic
