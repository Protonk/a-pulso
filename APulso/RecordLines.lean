import APulso.CycleLines
import APulso.EqualClasses
import APulso.MinorLine
import APulso.OneRecord

/-! To exclude collinear triples it suffices to embed the directions
in a finite configuration with enough permutations preserving its lines.
This permits permutations that do not preserve the real directions. -/

namespace APulso.Incidence
open Equiv
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem no_shared_line {σ : Perm X} {L : Finset X → Prop}
    (size : ∀ a, L a → a.card ≤ 5)
    (unique : ∀ {a b x y}, L a → L b → x ≠ y → x ∈ a → y ∈ a → x ∈ b → y ∈ b → a = b)
    (preserves : ∀ a, L a → L (a.map σ.toEmbedding))
    (cyc : σ.IsCycle) (prime : Nat.Prime σ.support.card) (many : 5 ≤ σ.support.card)
    (coprime : Nat.Coprime σ.support.card (Fintype.card X))
    (move : ∀ x y, ∃ e : Perm X, e x = y ∧ ∀ a, L a → L (a.map e.toEmbedding))
    {x y : X} (shared : ShareLine L x y) : x = y := by
  apply eq_of_coprime _ (cycle_closed size unique preserves cyc prime many) coprime shared
  intro u v
  obtain ⟨e,h,lines⟩ := move u v
  refine ⟨e,h,?_⟩
  rintro a b ⟨s,hs,large,ha,hb⟩
  exact ⟨_,lines s hs,by rwa [Finset.card_map],Finset.mem_map.mpr ⟨a,ha,rfl⟩,
    Finset.mem_map.mpr ⟨b,hb,rfl⟩⟩

end APulso.Incidence

namespace APulso.Interference.Cosine.Profile.Products
open APulso.Incidence
variable {m N : ℕ} {X : Type*} {L : Finset X → Prop}

theorem no_three_of_embedding (f : Slice m N ↪ X)
    (cover : ∀ x y z : Slice m N, x ≠ y → ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
      z.val = a • x.val + b • y.val → ShareLine L (f x) (f y))
    (few : ∀ {x y}, ShareLine L x y → x = y) : NoThree m N := by
  intro x hx y hy z hz a b ha hb eq
  by_contra ne
  have p : (⟨x,hx⟩ : Slice m N) ≠ ⟨y,hy⟩ := fun e => ne (congrArg Subtype.val e)
  exact p (f.injective (few (cover _ _ ⟨z,hz⟩ p a b ha hb eq)))

end APulso.Interference.Cosine.Profile.Products
