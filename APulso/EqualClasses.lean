import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic

/-! A relation preserved by enough permutations cannot stay on the
two sides of a cut of coprime size unless it relates only equal points.
Partition by membership in the cut after each permitted permutation. -/

namespace APulso.Incidence
open Finset

variable {X : Type*} [Fintype X]

/-- Each fibre has the same size. Any union of entire fibres has
cardinality divisible by that size. -/
theorem fibre_dvd {Y : Type*} [DecidableEq Y] (f : X → Y) (d : ℕ)
    (size : ∀ a, #{b | f b = f a} = d) (S : Finset X)
    (whole : ∀ a ∈ S, ∀ b, f b = f a → b ∈ S) : d ∣ S.card := by
  have count : S.card = (S.image f).card * d := by
    rw [card_eq_sum_card_image f S,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    rw [← size a]
    congr 1
    ext b
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => h.2,fun h => ⟨whole a ha b h,h⟩⟩
  rw [count]
  exact Nat.dvd_mul_left _ _

/-- No symmetry or transitivity of R is needed. For each pair of
points choose any permutation carrying one to the other that sends
related points to related points. -/
theorem eq_of_coprime {R : X → X → Prop} {B : Finset X}
    (move : ∀ x y, ∃ e : X ≃ X, e x = y ∧ ∀ a b, R a b → R (e a) (e b))
    (closed : ∀ x y, R x y → (x ∈ B ↔ y ∈ B))
    (coprime : Nat.Coprime B.card (Fintype.card X))
    {x y : X} (h : R x y) : x = y := by
  classical
  let P := {e : X ≃ X // ∀ a b, R a b → R (e a) (e b)}
  let f := fun a => {e : P | e.val a ∈ B}
  let part := fun a => univ.filter (fun b => f b = f a)
  have transport (a b : X) : (part a).card ≤ (part b).card := by
    obtain ⟨e,rfl,he⟩ := move a b
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro c hc
    have eq := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    ext g
    let comp : P := ⟨e.trans g.val,fun u v huv => g.property _ _ (he u v huv)⟩
    exact Set.ext_iff.mp eq comp
  have size (a : X) : (part a).card = (part x).card :=
    le_antisymm (transport a x) (transport x a)
  have count := fibre_dvd f _ size
  have small : (part x).card ∣ B.card := by
    apply count B
    intro a ha b hb
    let id : P := ⟨Equiv.refl X,fun _ _ hab => hab⟩
    exact (Set.ext_iff.mp hb id).mpr ha
  have large : (part x).card ∣ Fintype.card X :=
    count univ (fun _ _ _ _ => mem_univ _)
  have one := Nat.dvd_one.mp (coprime.gcd_eq_one ▸ Nat.dvd_gcd small large :
    (part x).card ∣ 1)
  have same : f x = f y := by
    ext g
    exact closed _ _ (g.property _ _ h)
  exact (card_eq_one_iff_existsUnique.mp one).unique
    (mem_filter.mpr ⟨mem_univ _,rfl⟩) (mem_filter.mpr ⟨mem_univ _,same.symm⟩)

end APulso.Incidence
