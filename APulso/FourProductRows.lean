import APulso.ProductRecovery
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! When four chosen rows of a difference have an invertible principal
block, these rows alone determine the entire rectangular difference. -/

namespace APulso.Interference.Cosine.Profile.Products
open Matrix
noncomputable section

variable {m : ℕ}
abbrev Four (m : ℕ) := Fin 4 → Fin (m+1)

def core (g : Table m) (r : Four m) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => g (r a) (front (r b))

def strip (g : Table m) (r : Four m) (j : Fin (2*m+1)) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun a _ => g (r a) j

theorem rebuild {g : Table m} (h : Small g) (symm : Symmetric g) {r : Four m}
    (good : (core g r).det ≠ 0) (i : Fin (m+1)) (j : Fin (2*m+1)) :
    g i j = ((strip g r (front i))ᵀ * (core g r)⁻¹ * strip g r j) 0 0 := by
  let B := strip g r j
  let C := (strip g r (front i))ᵀ
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => g i j
  let e : Fin 4 ⊕ Fin 1 ≃ Fin 5 := finSumFinEquiv
  let rows : Fin 4 ⊕ Fin 1 → Fin (m+1) := Sum.elim r (fun _ => i)
  let cols : Fin 4 ⊕ Fin 1 → Fin (2*m+1) := Sum.elim (front ∘ r) (fun _ => j)
  have eq : (block g (rows ∘ e.symm) (cols ∘ e.symm)).submatrix e e =
      Matrix.fromBlocks (core g r) B C D := by
    ext a b
    cases a <;> cases b <;>
      simp [block,rows,cols,core,B,C,D,strip,symm i]
  have det := h (rows ∘ e.symm) (cols ∘ e.symm)
  let _ := Matrix.invertibleOfIsUnitDet (core g r) (isUnit_iff_ne_zero.mpr good)
  rw [← Matrix.det_submatrix_equiv_self e,eq,Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv,Matrix.det_fin_one,Matrix.sub_apply] at det
  exact sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_left good)

theorem four_unique {g g' : Table m} {r : Four m}
    (hg : Small g) (hg' : Small g') (sg : Symmetric g) (sg' : Symmetric g')
    (good : (core g r).det ≠ 0) (same : ∀ a j, g (r a) j = g' (r a) j) : g = g' := by
  have a : core g r = core g' r := by ext; exact same _ _
  have b (j) : strip g r j = strip g' r j := by ext; exact same _ _
  funext i j
  rw [rebuild hg sg good, rebuild hg' sg' (a ▸ good : (core g' r).det ≠ 0),a,b,b]

/-- In the four selected rows it suffices to keep the upper triangle of
the core and the four entries of every other column. -/
theorem kept_unique {g g' : Table m} {r : Four m}
    (hg : Small g) (hg' : Small g') (sg : Symmetric g) (sg' : Symmetric g')
    (good : (core g r).det ≠ 0)
    (corner : ∀ a b, a ≤ b → g (r a) (front (r b)) = g' (r a) (front (r b)))
    (outside : ∀ j, j ∉ Set.range (front ∘ r) → ∀ a, g (r a) j = g' (r a) j) :
    g = g' := by
  apply four_unique hg hg' sg sg' good
  intro a j
  by_cases c : j ∈ Set.range (front ∘ r)
  · obtain ⟨b,rfl⟩ := c
    rcases le_total a b with ge|ge
    · exact corner a b ge
    exact (sg _ _).trans ((corner b a ge).trans (sg' _ _).symm)
  exact outside j c a

theorem kept_count (r : Four m) (distinct : Function.Injective r) :
    Fintype.card {p : Fin 4 × Fin 4 // p.1 ≤ p.2} +
      4 * Fintype.card {j : Fin (2*m+1) // j ∉ Set.range (front ∘ r)} = 8*m-2 := by
  have inj : Function.Injective (front ∘ r) := by
    intro a b h
    exact distinct (Fin.ext (congrArg (@Fin.val (2*m+1)) h))
  have card : Fintype.card (Set.range (front ∘ r)) = 4 := by
    rw [Set.card_range_of_injective inj,Fintype.card_fin]
  have min := Fintype.card_le_of_injective _ distinct
  have ten : Fintype.card {p : Fin 4 × Fin 4 // p.1 ≤ p.2} = 10 := by decide
  rw [ten,Fintype.card_subtype_compl,card,Fintype.card_fin]
  rw [Fintype.card_fin,Fintype.card_fin] at min
  omega

end
end APulso.Interference.Cosine.Profile.Products
