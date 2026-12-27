import APulso.FrameShift
import Mathlib.Analysis.Real.Cardinality

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.H5Translation Set Polynomial

/-- The parabola (1,x,x²) meets each resonance plane in at most two points. -/
theorem exists_direction : ∃ e : Fin 3 → ℝ, ∀ k : Lattice, k ≠ 0 → rate e k ≠ 0 := by
  let p (k : Lattice) : ℝ[X] := C (k.1 : ℝ) + C (k.2.1 : ℝ) * X^1 + C (k.2.2 : ℝ) * X^2
  have nz (k : Lattice) (hk : k ≠ 0) : p k ≠ 0 := by
    intro h
    have a := congrArg (fun f : ℝ[X] => f.coeff 0) h
    have b := congrArg (fun f : ℝ[X] => f.coeff 1) h
    have c := congrArg (fun f : ℝ[X] => f.coeff 2) h
    simp only [p, coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_zero] at a b c
    norm_num at a b c
    exact hk (Prod.ext a (Prod.ext b c))
  let bad := ⋃ k : {k : Lattice // k ≠ 0}, {x | (p k.val).IsRoot x}
  have cnt : bad.Countable := countable_iUnion fun k =>
    (finite_setOfPred_isRoot (nz k.val k.property)).countable
  obtain ⟨x,hx⟩ : ∃ x : ℝ, x ∉ bad := by
    by_contra! h
    exact (not_countable_univ_iff.mpr (inferInstance : Uncountable ℝ))
      (cnt.mono fun x _ => h x)
  refine ⟨![1,x,x^2], fun k hk h => hx (mem_iUnion.mpr ⟨⟨k,hk⟩, ?_⟩)⟩
  change (p k).eval x = 0
  simp [rate, Fin.sum_univ_three, coordinate, vector] at h
  simp [p]
  linarith

end APulso.Frame
