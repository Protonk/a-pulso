import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Interpolation with one fixed linear constraint. Each window need
only separate vectors, and the dates are chosen before the targets. -/

namespace APulso.Slice.Late
open Set Module

variable {m : ℕ}

/-- Until the last date is chosen, there is room to change the
coefficients without disturbing any previous measurement or `L`. -/
private theorem room (L : Fin (m+1) → ℝ) (F : ℝ → Fin (m+1) → ℝ)
    (τ : Fin m → ℝ) {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s) :
    ∃ z : Fin (m+1) → ℝ, z ≠ 0 ∧ L ⬝ᵥ z = 0 ∧ ∀ k ∈ s, F (τ k) ⬝ᵥ z = 0 := by
  let A : Matrix (Option s) (Fin (m+1)) ℝ :=
    Matrix.of (fun j => j.elim L (fun k => F (τ k)))
  have dim : finrank ℝ (Option s → ℝ) < finrank ℝ (Fin (m+1) → ℝ) := by
    simpa using Finset.card_lt_univ_of_notMem hi
  obtain ⟨z,hz,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) dim)
  have zero := LinearMap.mem_ker.mp hz
  exact ⟨z,ne,congrFun zero none,fun k hk => congrFun zero (some ⟨k,hk⟩)⟩

/-- Choose a date in each open window so that every vector of target
readings can be realized while keeping the linear constraint zero.
The windows may overlap, and the constraint may itself be zero. -/
theorem windows (L : Fin (m+1) → ℝ) (F : ℝ → Fin (m+1) → ℝ) (a b : Fin m → ℝ)
    (spans : ∀ i, ∀ x : Fin (m+1) → ℝ,
      (∀ t ∈ Ioo (a i) (b i), ∑ j, F t j * x j = 0) → ∀ j, x j = 0) :
    ∃ τ : Fin m → ℝ, (∀ i, τ i ∈ Ioo (a i) (b i)) ∧
      ∀ y : Fin m → ℝ, ∃ x : Fin (m+1) → ℝ,
        (∑ j, L j * x j = 0) ∧ ∀ i, ∑ j, F (τ i) j * x j = y i := by
  have fit (s : Finset (Fin m)) :
      ∃ τ : Fin m → ℝ, (∀ i ∈ s, τ i ∈ Ioo (a i) (b i)) ∧
        ∀ y : Fin m → ℝ, ∃ x : Fin (m+1) → ℝ,
          L ⬝ᵥ x = 0 ∧ ∀ i ∈ s, F (τ i) ⬝ᵥ x = y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp,fun _ => ⟨0,by simp⟩⟩
    | @insert i s hi ih =>
      obtain ⟨τ,dates,solve⟩ := ih
      obtain ⟨z,ne,hL,old⟩ := room L F τ hi
      obtain ⟨t,ht,detected⟩ : ∃ t ∈ Ioo (a i) (b i), F t ⬝ᵥ z ≠ 0 := by
        by_contra! silent
        exact ne (funext (spans i z silent))
      have away (k) (hk : k ∈ s) : Function.update τ i t k = τ k :=
        Function.update_of_ne (fun e : k = i => hi (e ▸ hk)) _ _
      refine ⟨Function.update τ i t,?_,?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | prev
        · simpa using ht
        rw [away k prev]
        exact dates k prev
      intro y
      obtain ⟨x,zero,hx⟩ := solve y
      refine ⟨x + ((y i - F t ⬝ᵥ x) / (F t ⬝ᵥ z)) • z,?_,?_⟩
      · rw [dotProduct_add,dotProduct_smul,zero,hL,smul_zero,add_zero]
      intro k hk
      rw [dotProduct_add,dotProduct_smul]
      rcases Finset.mem_insert.mp hk with rfl | prev
      · rw [Function.update_self,smul_eq_mul,div_mul_cancel₀ _ detected,add_sub_cancel]
      rw [away k prev,hx k prev,old k prev,smul_zero,add_zero]
  obtain ⟨τ,dates,solve⟩ := fit Finset.univ
  refine ⟨τ,fun i => dates i (Finset.mem_univ i),fun y => ?_⟩
  obtain ⟨x,zero,hx⟩ := solve y
  exact ⟨x,zero,fun i => hx i (Finset.mem_univ i)⟩

end APulso.Slice.Late
