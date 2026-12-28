import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! A single prime cycle of length at least five cannot move only
part of a line containing three to five points. -/

namespace APulso.Incidence
open Equiv Equiv.Perm Finset
variable {X : Type*}

def ShareLine (L : Finset X → Prop) (x y : X) : Prop :=
  ∃ a, L a ∧ 3 ≤ a.card ∧ x ∈ a ∧ y ∈ a

variable {σ : Perm X} {L : Finset X → Prop}

private theorem maps_line_pow (preserves : ∀ a, L a → L (a.map σ.toEmbedding))
    {a : Finset X} (ha : L a) (n : ℕ) : L (a.map (σ ^ n).toEmbedding) := by
  induction n with
  | zero =>
    change L (a.map (Function.Embedding.refl X))
    rwa [map_refl]
  | succ n ih =>
    have h := preserves _ ih
    rw [map_map] at h
    rw [pow_succ']
    exact h

variable [Fintype X] [DecidableEq X]

private theorem whole_cycle {a : Finset X} {x : X} (cyc : σ.IsCycle)
    (stable : a.map σ.toEmbedding = a) (hx : x ∈ a) (moves : σ x ≠ x) :
    σ.support ⊆ a := by
  have orbit (n : ℕ) : (σ ^ n) x ∈ a := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ', mul_apply, ← stable]
      exact mem_map.mpr ⟨_,ih,rfl⟩
  intro y hy
  obtain ⟨n,rfl⟩ := cyc.exists_pow_eq moves (mem_support.mp hy)
  exact orbit n

/-- If a line has a fixed point and a moved point, one nontrivial
power returns the line to itself. A prime cycle is still a single
cycle under that power. Its support and the fixed point cannot fit. -/
theorem cycle_closed
    (size : ∀ a, L a → a.card ≤ 5)
    (unique : ∀ {a b x y}, L a → L b → x ≠ y → x ∈ a → y ∈ a → x ∈ b → y ∈ b → a = b)
    (preserves : ∀ a, L a → L (a.map σ.toEmbedding))
    (cyc : σ.IsCycle) (prime : Nat.Prime σ.support.card) (many : 5 ≤ σ.support.card) :
    ∀ x y, ShareLine L x y → (x ∈ σ.support ↔ y ∈ σ.support) := by
  rintro x y ⟨a,ha,three,hx,hy⟩
  suffices same : ∀ u v, u ∈ a → v ∈ a → u ∈ σ.support → v ∈ σ.support from
    ⟨same x y hx hy, same y x hy hx⟩
  intro u v hu hv moved
  by_contra fixed
  have small : ({u,v} : Finset X).card < a.card := lt_of_le_of_lt card_le_two three
  obtain ⟨z,hz,other⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_singleton,not_or] at other
  obtain ⟨n,hn,hit⟩ : ∃ n : ℕ, (σ ^ n) u ≠ u ∧ z ∈ a.map (σ ^ n).toEmbedding := by
    by_cases h : z ∈ σ.support
    · obtain ⟨n,eq⟩ := cyc.exists_pow_eq (mem_support.mp moved) (mem_support.mp h)
      exact ⟨n,eq.symm ▸ other.1,mem_map.mpr ⟨u,hu,eq⟩⟩
    refine ⟨1,?_,?_⟩
    · simpa using moved
    rw [pow_one]
    exact mem_map.mpr ⟨z,hz,notMem_support.mp h⟩
  have stable : a.map (σ ^ n).toEmbedding = a :=
    unique (maps_line_pow preserves ha n) ha other.2 hit
      (mem_map.mpr ⟨v,hv,pow_apply_eq_self_of_apply_eq_self (notMem_support.mp fixed) n⟩) hz hv
  rw [← cyc.orderOf] at prime
  have coprime : n.Coprime (orderOf σ) := by
    rw [Nat.coprime_comm,prime.coprime_iff_not_dvd,orderOf_dvd_iff_pow_eq_one]
    exact fun eq => hn (by rw [eq,one_apply])
  have sub := whole_cycle (cyc.pow_iff.mpr coprime) stable hu hn
  rw [support_pow_coprime coprime] at sub
  have count := (card_le_card (insert_subset hv sub)).trans (size a ha)
  rw [card_insert_of_notMem fixed] at count
  omega

end APulso.Incidence
