import Toromi.Sobolev
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Card

/-! Read the three coordinates of a signed Fourier key modulo successive
powers of a common base. A refinement adds one digit per coordinate. -/

namespace APulso.ResidueTree
open Toromi.Sobolev Finset

/-- Depth zero has one class. Coordinates can be negative. -/
def residue (b m : ℕ) (p : Lattice) : Lattice :=
  (p.1 % (b : ℤ)^m, p.2.1 % (b : ℤ)^m, p.2.2 % (b : ℤ)^m)

theorem residue_zero (b : ℕ) (p : Lattice) : residue b 0 p = 0 := by
  simp [residue]

variable {b m n : ℕ} {p q : Lattice}

theorem refines (h : m ≤ n) (p : Lattice) :
    residue b m (residue b n p) = residue b m p := by
  simp only [residue, Int.emod_emod_of_dvd _ (pow_dvd_pow (b : ℤ) h)]

/-- Occupied children are distinct finer classes, even when infinitely
many keys of the ambient set lie in the current class. -/
def children (b m : ℕ) (S : Set Lattice) (p : Lattice) : Set Lattice :=
  residue b (m+1) '' {q ∈ S | residue b m q = residue b m p}

theorem children_eq (S : Set Lattice) (h : residue b m p = residue b m q) :
    children b m S p = children b m S q := by
  simp only [children, h]

private def choices (b : ℕ) := range b ×ˢ (range b ×ˢ range b)

private def refineKey (b m : ℕ) (p : Lattice) (d : ℕ × ℕ × ℕ) : Lattice :=
  (p.1 + (b : ℤ)^m * d.1, p.2.1 + (b : ℤ)^m * d.2.1, p.2.2 + (b : ℤ)^m * d.2.2)

private theorem digit (hb : 2 ≤ b) (m : ℕ) (z : ℤ) :
    ∃ d : ℕ, d < b ∧ z % (b : ℤ)^m + (b : ℤ)^m * d = z % (b : ℤ)^(m+1) := by
  have pos : 0 < (b : ℤ) := by omega
  let y := z % (b : ℤ)^(m+1)
  have nn : 0 ≤ y := Int.emod_nonneg _ (by positivity)
  have nd := Int.ediv_nonneg nn (pow_nonneg pos.le m)
  refine ⟨(y / (b : ℤ)^m).toNat, (Int.toNat_lt nd).mpr ?_, ?_⟩
  · apply Int.ediv_lt_of_lt_mul (by positivity)
    rw [← pow_succ']
    exact Int.emod_lt_of_pos _ (by positivity)
  · rw [Int.toNat_of_nonneg nd]
    have h := Int.emod_add_mul_ediv y ((b : ℤ)^m)
    rwa [show y % (b : ℤ)^m = z % (b : ℤ)^m from
      Int.emod_emod_of_dvd z (pow_dvd_pow _ (Nat.le_succ m))] at h

private theorem child_digits (hb : 2 ≤ b) (m : ℕ) (S : Set Lattice) (p : Lattice) :
    children b m S p ⊆ refineKey b m (residue b m p) '' ↑(choices b) := by
  rintro _ ⟨q, ⟨_, h⟩, rfl⟩
  obtain ⟨i, hi, ei⟩ := digit hb m q.1
  obtain ⟨j, hj, ej⟩ := digit hb m q.2.1
  obtain ⟨k, hk, ek⟩ := digit hb m q.2.2
  rw [← h]
  exact ⟨(i,j,k), by simp [choices, hi, hj, hk], Prod.ext ei (Prod.ext ej ek)⟩

theorem children_finite (hb : 2 ≤ b) (m : ℕ) (S : Set Lattice) (p : Lattice) :
    (children b m S p).Finite :=
  ((choices b).finite_toSet.image _).subset (child_digits hb m S p)

theorem children_bound (hb : 2 ≤ b) (m : ℕ) (S : Set Lattice) (p : Lattice) :
    (children b m S p).ncard ≤ b^3 := by
  refine (Set.ncard_le_ncard (child_digits hb m S p)
    ((choices b).finite_toSet.image _)).trans ((Set.ncard_image_le (choices b).finite_toSet).trans ?_)
  rw [Set.ncard_coe_finset, choices, card_product, card_product, card_range]
  exact le_of_eq (by ring)

private theorem same_coord {x y : ℤ} (h : x % (b : ℤ)^m = y % (b : ℤ)^m)
    (lt : x.natAbs + y.natAbs < b^m) : x = y := by
  by_contra ne
  have dvd : (b : ℤ)^m ∣ y - x := Int.modEq_iff_dvd.mp h
  have le := (Int.natAbs_le_of_dvd_ne_zero dvd (sub_ne_zero.mpr (Ne.symm ne))).trans
    (Int.natAbs_sub_le y x)
  rw [Int.natAbs_pow, Int.natAbs_natCast, add_comm] at le
  exact lt.not_ge le

/-- A modulus strictly larger than the diameter separates the keys. -/
theorem separate {r : ℝ} (hr : 2*r < (b : ℝ)^m)
    (hp : length p ≤ r) (hq : length q ≤ r) (h : residue b m p = residue b m q) :
    p = q := by
  have lt : radius p + radius q < b^m := by
    have h' : (radius p : ℝ) + radius q < (b : ℝ)^m := by
      linarith only [hr, (radius_le p).trans hp, (radius_le q).trans hq]
    exact_mod_cast h'
  simp only [residue, Prod.mk.injEq] at h
  unfold radius at lt
  exact Prod.ext (same_coord h.1 (by omega)) (Prod.ext
    (same_coord h.2.1 (by omega)) (same_coord h.2.2 (by omega)))

end APulso.ResidueTree
