import APulso.RelayInterval

/-! Pack a fixed family of unordered splits by four-edge squares. The
choice of an edge and the stopping rule use only the labels. -/

namespace APulso.SquarePacking
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime RelayOrders RelayVertices RelayPositive Finset
open scoped Classical
noncomputable section

/-- On a tie use the first input recorded by the fixed representative. -/
def short (e : Order) : Lattice :=
  if length e.2 ≤ length (e.1-e.2) then e.2 else e.1-e.2

def other (e : Order) : Lattice := e.1 - short e

theorem short_cases (e : Order) :
    (short e = e.2 ∧ other e = e.1-e.2) ∨
    (short e = e.1-e.2 ∧ other e = e.2) := by
  by_cases h : length e.2 ≤ length (e.1-e.2) <;> simp [other, short, h]

theorem short_le (e : Order) : length (short e) ≤ length (other e) := by
  by_cases h : length e.2 ≤ length (e.1-e.2)
  · simpa only [other, short, if_pos h] using h
  simpa only [other, short, if_neg h, sub_sub_cancel] using le_of_not_ge h

theorem short_inc (e : Order) : inc e (false,short e) :=
  (short_cases e).elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)

theorem c_short (v : State) (e : Order) : c v e = c v (e.1, short e) := by
  rcases short_cases e with a|a <;> simp [a.1, c, add_comm]

/-- Row and column indices, in that order. -/
def ends (e : Order) : Lattice × Lattice := (short e, e.1)

variable {G F : Finset Order} {D : ℝ}

theorem ends_inj (ho : Oriented G) : Set.InjOn ends ↑G := by
  intro e he f hf h
  have ep : short e = short f := congrArg Prod.fst h
  exact RelayDeletion.determined ho he hf (congrArg Prod.snd h) (short_inc e)
    (ep.symm ▸ short_inc f : inc f (false,short e))

def neighbors (F : Finset Order) (p : Lattice) : Finset Lattice :=
  (F.filter fun e => short e = p).image Prod.fst

theorem mem_neighbors {p k : Lattice} :
    k ∈ neighbors F p ↔ (p,k) ∈ F.image ends := by
  simp only [neighbors, mem_image, mem_filter, ends, Prod.mk.injEq, and_assoc]

theorem neighbors_sub (F : Finset Order) (p : Lattice) :
    neighbors F p ⊆ F.image Prod.fst :=
  image_subset_image (filter_subset _ _)

/-- Sum the product of row and column weights over the edge set. -/
theorem sum_neighbors (ho : Oriented F) (f g : Lattice → ℝ) :
    (∑ e ∈ F, f (short e) * g e.1) =
      ∑ p ∈ F.image short, f p * ∑ k ∈ neighbors F p, g k := by
  rw [← sum_fiberwise_of_maps_to (g := short) (t := F.image short)
    (fun _ he => mem_image_of_mem short he)]
  refine sum_congr rfl fun p _ => ?_
  have inj : Set.InjOn (Prod.fst : Order → Lattice) ↑(F.filter fun e => short e = p) := by
    intro e he a ha eq
    obtain ⟨he,hp⟩ := mem_filter.mp he
    obtain ⟨ha,hq⟩ := mem_filter.mp ha
    exact ends_inj ho he ha (Prod.ext (hp.trans hq.symm) eq)
  rw [neighbors, sum_image inj, mul_sum]
  exact sum_congr rfl fun _ he => by rw [(mem_filter.mp he).2]

/-- Four actual splits, indexed by two shorter inputs and two outputs. -/
structure Square where
  p₁ : Lattice
  p₂ : Lattice
  k₁ : Lattice
  k₂ : Lattice
  e₁₁ : Order
  e₁₂ : Order
  e₂₁ : Order
  e₂₂ : Order
  hp : p₁ ≠ p₂
  hk : k₁ ≠ k₂
  h₁₁ : short e₁₁ = p₁ ∧ e₁₁.1 = k₁
  h₁₂ : short e₁₂ = p₁ ∧ e₁₂.1 = k₂
  h₂₁ : short e₂₁ = p₂ ∧ e₂₁.1 = k₁
  h₂₂ : short e₂₂ = p₂ ∧ e₂₂.1 = k₂

def Square.edges (s : Square) : Finset Order := {s.e₁₁, s.e₁₂, s.e₂₁, s.e₂₂}

theorem Square.card (s : Square) : s.edges.card = 4 := by
  have row {e f : Order} (a : short e = s.p₁) (b : short f = s.p₂) : e ≠ f :=
    fun h => s.hp (a.symm.trans ((congrArg short h).trans b))
  have col {e f : Order} (a : e.1 = s.k₁) (b : f.1 = s.k₂) : e ≠ f :=
    fun h => s.hk (a.symm.trans ((congrArg Prod.fst h).trans b))
  simp [edges, col s.h₁₁.2 s.h₁₂.2, col s.h₂₁.2 s.h₂₂.2,
    row s.h₁₁.1 s.h₂₁.1, row s.h₁₁.1 s.h₂₂.1, row s.h₁₂.1 s.h₂₁.1, row s.h₁₂.1 s.h₂₂.1]

def Square.mark (s : Square) : ℝ :=
  length (s.k₁-s.p₁)^2 + length (s.k₂-s.p₂)^2 -
    length (s.k₂-s.p₁)^2 - length (s.k₁-s.p₂)^2

theorem Square.mark_eq (s : Square) :
    s.mark = length (other s.e₁₁)^2 + length (other s.e₂₂)^2 -
      length (other s.e₁₂)^2 - length (other s.e₂₁)^2 := by
  simp only [mark, other, s.h₁₁.1, s.h₁₁.2, s.h₁₂.1, s.h₁₂.2,
    s.h₂₁.1, s.h₂₁.2, s.h₂₂.1, s.h₂₂.2]

def Low (F : Finset Order) (D : ℝ) : Prop :=
  ∀ s : Square, s.edges ⊆ F → |s.mark| ≤ D

theorem Low.mono (h : Low G D) (sub : F ⊆ G) : Low F D :=
  fun s hs => h s (hs.trans sub)

/-- Two distinct rows and two common columns in the remainder. -/
theorem Low.four (h : Low F D) {p₁ p₂ k₁ k₂ : Lattice} (hp : p₁ ≠ p₂) (hk : k₁ ≠ k₂)
    (a : (p₁,k₁) ∈ F.image ends) (b : (p₁,k₂) ∈ F.image ends)
    (c : (p₂,k₁) ∈ F.image ends) (d : (p₂,k₂) ∈ F.image ends) :
    |length (k₁-p₁)^2 + length (k₂-p₂)^2 - length (k₂-p₁)^2 - length (k₁-p₂)^2| ≤ D := by
  obtain ⟨e,he,ea⟩ := mem_image.mp a
  obtain ⟨f,hf,fb⟩ := mem_image.mp b
  obtain ⟨g,hg,gc⟩ := mem_image.mp c
  obtain ⟨i,hi,id⟩ := mem_image.mp d
  simp only [ends, Prod.mk.injEq] at ea fb gc id
  exact h ⟨p₁,p₂,k₁,k₂,e,f,g,i,hp,hk,ea,fb,gc,id⟩ (by
    simp only [Square.edges, insert_subset_iff, singleton_subset_iff]
    exact ⟨he,hf,hg,hi⟩)

structure Packing (G : Finset Order) (D : ℝ) where
  squares : Finset Square
  inside : ∀ s ∈ squares, s.edges ⊆ G
  large : ∀ s ∈ squares, D < |s.mark|
  separate : (squares : Set Square).PairwiseDisjoint Square.edges
  low : Low (G \ squares.biUnion Square.edges) D

private theorem exists_packing (G : Finset Order) (D : ℝ) : Nonempty (Packing G D) := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases h : Low G D
    · exact ⟨⟨∅,by simp,by simp,by simp,h.mono sdiff_subset⟩⟩
    unfold Low at h
    push Not at h
    obtain ⟨s,hs,hd⟩ := h
    obtain ⟨p⟩ := ih _ (sdiff_ssubset hs ⟨s.e₁₁,by simp [Square.edges]⟩)
    refine ⟨⟨insert s p.squares,?_,?_,?_,?_⟩⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hs
      exact (p.inside a ha).trans sdiff_subset
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hd
      exact p.large a ha
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨p.separate, fun a ha _ => disjoint_left.mpr ?_⟩
      exact fun _ he hf => (mem_sdiff.mp (p.inside a ha hf)).2 he
    · rw [biUnion_insert]
      apply p.low.mono
      intro e he
      obtain ⟨hG,hn⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hG,fun a => hn (mem_union_left _ a)⟩,
        fun b => hn (mem_union_right _ b)⟩

/-- Choose once, for all dates on which this graph is used. -/
def pack (G : Finset Order) (D : ℝ) : Packing G D := Classical.choice (exists_packing G D)

namespace Packing

variable (p : Packing G D)

def covered := p.squares.biUnion Square.edges

def remaining := G \ p.covered

theorem covered_sub : p.covered ⊆ G := by
  intro e he
  obtain ⟨s,hs,h⟩ := mem_biUnion.mp he
  exact p.inside s hs h

theorem remaining_sub : p.remaining ⊆ G := sdiff_subset

theorem sum (w : Order → ℝ) :
    (∑ e ∈ p.covered, w e) = ∑ s ∈ p.squares, ∑ e ∈ s.edges, w e :=
  sum_biUnion p.separate

theorem share (w : Order → ℝ) {ε : ℝ}
    (h : (∑ e ∈ p.remaining, w e) < ε * ∑ e ∈ G, w e) :
    (1-ε)*(∑ e ∈ G, w e) < ∑ e ∈ p.covered, w e := by
  have split : (∑ e ∈ p.remaining, w e) + (∑ e ∈ p.covered, w e) = ∑ e ∈ G, w e :=
    sum_sdiff p.covered_sub
  linarith

end Packing
end
end APulso.SquarePacking
