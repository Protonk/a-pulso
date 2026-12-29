import APulso.ResidueTree

/-! A path may fail the requested number of branchings in any one of
a finite collection of bases. Count the union at a single output. -/

namespace APulso.ResidueBases
open Toromi.Sobolev Finset
open scoped Classical
noncomputable section

def cost (B : Finset ℕ) (s D : ℕ) : ℝ := 1 + ∑ b ∈ B, ResidueTree.cost b s D

variable {B : Finset ℕ} {s D : ℕ} {S : Set Lattice} {F : Finset Lattice} {r : ℝ}

theorem cost_pos (hb : ∀ b ∈ B, 2 ≤ b) (s D : ℕ) : 0 < cost B s D :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun b h => (ResidueTree.cost_pos (hb b h) s D).le)

theorem count (hb : ∀ b ∈ B, 2 ≤ b) (hs : s ≤ 3) (sub : ∀ p ∈ F, p ∈ S)
    (thin : ∀ p ∈ F, ∃ b ∈ B, ResidueTree.Sparse b s D S p) (hr : 1 ≤ r)
    (ball : ∀ p ∈ F, length p ≤ r) :
    (F.card : ℝ) ≤ cost B s D * r^s := by
  let group := fun b => F.filter (ResidueTree.Sparse b s D S)
  have cover : F ⊆ B.biUnion group := by
    intro p hp
    obtain ⟨b, h, bad⟩ := thin p hp
    exact mem_biUnion.mpr ⟨b, h, mem_filter.mpr ⟨hp, bad⟩⟩
  have size := (card_le_card cover).trans card_biUnion_le
  calc
    (F.card : ℝ) ≤ ∑ b ∈ B, ((group b).card : ℝ) := by exact_mod_cast size
    _ ≤ ∑ b ∈ B, ResidueTree.cost b s D * r^s := by
      refine sum_le_sum fun b h => ResidueTree.count (S := S) (hb b h) hs ?_ ?_ hr ?_
      · exact fun p hp => sub p (mem_filter.mp hp).1
      · exact fun _ hp => (mem_filter.mp hp).2
      · exact fun p hp => ball p (mem_filter.mp hp).1
    _ ≤ cost B s D * r^s := by
      rw [← sum_mul, cost, add_mul]
      exact le_add_of_nonneg_left (by positivity)

end
end APulso.ResidueBases
