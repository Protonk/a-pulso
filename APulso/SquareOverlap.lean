import APulso.SquareMatrix
import APulso.SquarePacking
import APulso.SquarePlane
import APulso.SquareRate

/-! Count common outputs of the actual shorter inputs in the remainder.
The diagonal pays for a single row. The other rows use the lattice
planes forced by the alternating differences of the heat rates. -/

namespace APulso.SquarePacking
open Toromi.Sobolev RelayOrders RelayPositive Finset
noncomputable section

theorem Square.integer_mark (s : Square) :
    s.mark = (SquareRate.mark s.p₁ s.p₂ s.k₁ s.k₂ : ℝ) :=
  (SquareRate.mark_eq ..).symm

variable {D r P : ℕ} {F : Finset Order}

/-- Every two common columns have a bounded integer mark. For a
repeated column the alternating difference is zero. -/
theorem Low.common (h : Low F D) {p q k l : Lattice} (hp : p ≠ q)
    (hk : k ∈ neighbors F p ∩ neighbors F q) (hl : l ∈ neighbors F p ∩ neighbors F q) :
    |SquareRate.mark p q k l| ≤ (D:ℤ) := by
  by_cases eq : k = l
  · simp [eq, SquareRate.mark, CyclicSheets.dot]
  have b := h.four hp eq (mem_neighbors.mp (mem_inter.mp hk).1)
    (mem_neighbors.mp (mem_inter.mp hl).1) (mem_neighbors.mp (mem_inter.mp hk).2)
    (mem_neighbors.mp (mem_inter.mp hl).2)
  rw [← SquareRate.mark_eq] at b
  exact_mod_cast b

private theorem inside {p : Lattice} (ht : length p < 2 * (P:ℝ)) : p ∈ cube (2*P) := by
  rw [mem_cube]
  exact_mod_cast ((radius_le p).trans ht.le)

/-- Row sum of the Gram matrix, with the two frequency cutoffs kept
separate. This estimate applies to each subgraph of the remainder. -/
theorem Low.overlap (h : Low F D) (hr : 0 < r) (hPr : P ≤ r)
    (row : ∀ e ∈ F, length (short e) < 2 * (P:ℝ))
    (col : ∀ e ∈ F, length e.1 < 2 * (r:ℝ))
    (p : Lattice) (hp : p ∈ F.image short) :
    (∑ q ∈ F.image short, ((neighbors F p ∩ neighbors F q).card : ℝ)) ≤
      125 * (r:ℝ)^3 + 33696 * (2*(D:ℝ)+1) * (r:ℝ)^2 * (P:ℝ)^2 := by
  have rows : F.image short ⊆ cube (2*P) := by
    intro q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    exact inside (row e he)
  have cols : neighbors F p ⊆ cube (2*r) := by
    intro k hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp (neighbors_sub F p hk)
    exact inside (col e he)
  rw [← add_sum_erase _ _ hp]
  apply add_le_add
  · rw [inter_self]
    exact (Nat.cast_le.mpr (card_le_card cols)).trans (SquarePlane.cube_count hr)
  exact SquarePlane.common_bound hr hPr (rows hp) _ rows
    (fun q => neighbors F p ∩ neighbors F q) (fun _ _ => inter_subset_left.trans cols)
    (fun _ _ neq _ hk _ hl => h.common neq.symm hk hl)

/-- The row and column tests are arbitrary real arrays. Orientation
ensures that each occupied matrix entry is counted only once. -/
theorem Low.test (h : Low F D) (ho : Oriented F) (hr : 0 < r) (hPr : P ≤ r)
    (row : ∀ e ∈ F, length (short e) < 2 * (P:ℝ))
    (col : ∀ e ∈ F, length e.1 < 2 * (r:ℝ)) (f g : Lattice → ℝ) :
    (∑ e ∈ F, f (short e) * g e.1)^2 ≤
      (125 * (r:ℝ)^3 + 33696 * (2*(D:ℝ)+1) * (r:ℝ)^2 * (P:ℝ)^2) *
      (∑ p ∈ F.image short, (f p)^2) * ∑ k ∈ F.image Prod.fst, (g k)^2 := by
  rw [sum_neighbors ho]
  exact SquareMatrix.bound (neighbors F) _ _ f g (fun _ _ => neighbors_sub F _)
    (h.overlap hr hPr row col)

def constant (D : ℕ) : ℝ := 125 + 33696 * (2*(D:ℝ)+1)

/-- When only the largest length is restricted, use its cutoff for
both projections and absorb the diagonal into the fourth power. -/
theorem Low.shell (h : Low F D) (hr : 0 < r) (upper : ∀ e ∈ F, longest e < 2 * (r:ℝ))
    (p : Lattice) (hp : p ∈ F.image short) :
    (∑ q ∈ F.image short, ((neighbors F p ∩ neighbors F q).card : ℝ)) ≤
      constant D * (r:ℝ)^4 := by
  have row (e) (he : e ∈ F) : length (short e) < 2 * (r:ℝ) := by
    have le := (max_lt_iff.mp (upper e he)).2
    rcases short_cases e with a|a
    · rw [a.1]; exact (max_lt_iff.mp le).2
    rw [a.1]; exact (max_lt_iff.mp le).1
  have col (e) (he : e ∈ F) := (max_lt_iff.mp (upper e he)).1
  apply (h.overlap hr le_rfl row col p hp).trans
  have one : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have step := pow_le_pow_right₀ one (by decide : 3 ≤ 4)
  unfold constant
  linarith only [step]

end
end APulso.SquarePacking
