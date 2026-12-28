import APulso.EqualClasses
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! One coordinate separates all points if its equalities are preserved
by a transitive action and a sufficiently long cycle of coprime size,
unless the coordinate is constant. -/

namespace APulso.Incidence
open Equiv Equiv.Perm Finset
variable {X Y : Type*} [Fintype X] {f : X → Y}

noncomputable def fibre (f : X → Y) (x : X) : Finset X := by
  classical
  exact univ.filter fun y => f y = f x

@[simp] theorem mem_fibre {x y : X} : y ∈ fibre f x ↔ f y = f x := by
  simp [fibre]

variable (move : ∀ x y, ∃ e : X ≃ X, e x = y ∧ ∀ a b, f a = f b → f (e a) = f (e b))
include move

theorem coordinate_fibre_dvd (x : X) : (fibre f x).card ∣ Fintype.card X := by
  classical
  have le (a b : X) : (fibre f a).card ≤ (fibre f b).card := by
    obtain ⟨e,rfl,he⟩ := move a b
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro z hz
    exact mem_fibre.mpr (he _ _ (mem_fibre.mp hz))
  have size (a : X) : (fibre f a).card = (fibre f x).card :=
    le_antisymm (le a x) (le x a)
  exact fibre_dvd f _ size univ (fun _ _ _ _ => mem_univ _)

variable [DecidableEq X] {σ : Perm X}

/-- A fixed point sharing a value with one moved point shares that
value with the entire cycle. Otherwise equality respects the cut. -/
theorem constant_or_injective
    (cyc : σ.IsCycle) (preserves : ∀ a b, f a = f b → f (σ a) = f (σ b))
    (coprime : Nat.Coprime σ.support.card (Fintype.card X))
    (whole : ∀ x ∈ σ.support, σ.support ⊆ fibre f x → fibre f x = univ) :
    (∀ x y, f x = f y) ∨ Function.Injective f := by
  by_cases h : ∀ x y, f x = f y
  · exact Or.inl h
  have closed (a b : X) (eq : f a = f b) (ha : a ∈ σ.support) : b ∈ σ.support := by
    by_contra hb
    have orbit (n : ℕ) : f ((σ ^ n) a) = f b := by
      induction n with
      | zero => exact eq
      | succ n ih =>
        rw [pow_succ',mul_apply]
        simpa only [notMem_support.mp hb] using preserves _ _ ih
    have all : σ.support ⊆ fibre f a := by
      intro z hz
      obtain ⟨n,rfl⟩ := cyc.exists_pow_eq (mem_support.mp ha) (mem_support.mp hz)
      exact mem_fibre.mpr ((orbit n).trans eq.symm)
    have val (z : X) : f z = f a := mem_fibre.mp (by rw [whole a ha all]; exact mem_univ _)
    exact h fun x y => (val x).trans (val y).symm
  right
  intro x y eq
  exact eq_of_coprime (R := fun a b => f a = f b) move
    (fun a b e => ⟨closed a b e,closed b a e.symm⟩) coprime eq

theorem constant_or_injective_of_dvd
    (cyc : σ.IsCycle) (preserves : ∀ a b, f a = f b → f (σ a) = f (σ b))
    (coprime : Nat.Coprime σ.support.card (Fintype.card X))
    (large : ∀ d, d ∣ Fintype.card X → σ.support.card ≤ d → d = Fintype.card X) :
    (∀ x y, f x = f y) ∨ Function.Injective f := by
  apply constant_or_injective move cyc preserves coprime
  intro x _ sub
  exact eq_univ_of_card _ (large _ (coordinate_fibre_dvd move x) (card_le_card sub))

end APulso.Incidence
