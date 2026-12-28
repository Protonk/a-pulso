import APulso.OneCoordinate
import APulso.OrbitSizes
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Tests on a single orbit. A coordinate with one nonzero value
never vanishes when the permutations preserve zeros. For the given
cycle lengths, preserving equalities forces every nonconstant
coordinate to distinguish all points, including a ratio. -/

namespace APulso.Incidence
open Equiv Finset

variable {X Y K : Type*}

theorem nonzero_everywhere [Zero K] {f : X → K}
    (move : ∀ x y, ∃ e : Perm X, e x = y ∧ ∀ a, f a = 0 → f (e a) = 0)
    (hit : ∃ y, f y ≠ 0) : ∀ x, f x ≠ 0 := by
  obtain ⟨y,hy⟩ := hit
  intro x hx
  obtain ⟨e,rfl,he⟩ := move x y
  exact hy (he x hx)

variable [Fintype X] [DecidableEq X] {σ : Perm X}

/-- A fibre containing the 43-cycle must have size dividing the
total, and its other points must come in whole cycles of the original
permutation. This rules out every proper such fibre. -/
theorem coordinate_injective {t : X → Y}
    (move : ∀ x y, ∃ e : Perm X, e x = y ∧ ∀ a b, t a = t b → t (e a) = t (e b))
    (cyc : σ.IsCycle) (preserves : ∀ a b, t a = t b → t (σ a) = t (σ b))
    (total : Fintype.card X = 16745) (size : σ.support.card = 43)
    (allowed : ∀ x ∈ σ.support, σ.support ⊆ fibre t x →
      ∃ s : List Nat, s.Sublist others43 ∧ (fibre t x).card = 43 + s.sum)
    (different : ∃ x y, t x ≠ t y) : Function.Injective t := by
  have coprime : Nat.Coprime σ.support.card (Fintype.card X) := by
    rw [size,total]
    decide
  have whole (x) (hx : x ∈ σ.support) (sub : σ.support ⊆ fibre t x) : fibre t x = univ := by
    have dv := coordinate_fibre_dvd move x
    rw [total] at dv
    exact eq_univ_of_card _ ((class_size dv (allowed x hx sub)).trans total.symm)
  obtain ⟨x,y,ne⟩ := different
  exact (constant_or_injective move cyc preserves coprime whole).resolve_left
    (fun same => ne (same x y))

/-- A single unequal cross-product excludes the constant ratio. -/
theorem ratio_injective [CommGroupWithZero K] {f g : X → K} (nz : ∀ x, g x ≠ 0)
    (move : ∀ x y, ∃ e : Perm X, e x = y ∧ ∀ a b,
      f a / g a = f b / g b → f (e a) / g (e a) = f (e b) / g (e b))
    (cyc : σ.IsCycle)
    (preserves : ∀ a b, f a / g a = f b / g b → f (σ a) / g (σ a) = f (σ b) / g (σ b))
    (total : Fintype.card X = 16745) (size : σ.support.card = 43)
    (allowed : ∀ x ∈ σ.support, σ.support ⊆ fibre (fun a => f a / g a) x →
      ∃ s : List Nat, s.Sublist others43 ∧
        (fibre (fun a => f a / g a) x).card = 43 + s.sum)
    (different : ∃ x y, f x * g y ≠ f y * g x) : Function.Injective (fun x => f x / g x) := by
  apply coordinate_injective move cyc preserves total size allowed
  obtain ⟨x,y,ne⟩ := different
  exact ⟨x,y,fun eq => ne ((div_eq_div_iff (nz x) (nz y)).mp eq)⟩

end APulso.Incidence
