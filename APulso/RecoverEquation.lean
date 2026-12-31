import APulso.SmoothArc
import Toromi.TorusExtraction

/-! Recover the signed row equation from physical momentum. This direction
needs no arc. One derivative of the coefficients suffices to identify the
derivative of the synthesized velocity and recover each of its modes. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.TorusSeries Set

/-- On a nondegenerate closed interval the derivative is unique even
at either endpoint. Equal absolutely convergent Fourier sums there give
equal coefficients by extraction on a single period. -/
theorem PeriodicPair.rows_derivative {s H : ℝ} {u : ℝ → State} {f : ℝ → Coeffs}
    (pair : PeriodicPair u f s H) (st : s < H)
    (hu : Rows (Icc s H) 1 (fun t => (u t).val)) (hf : Rows (Icc s H) 0 f)
    (t : ℝ) (ht : t ∈ Icc s H) (k : Lattice) :
    HasDerivWithinAt (fun r => (u r).val k)
      (vectorField 1 (u t).val k + f t k) (Icc s H) t := by
  have h := hu.lower
  obtain ⟨_,v,hv,d⟩ := hu
  have eq (j : Fin 3) : velocity (v t) j = velocity (vectorField 1 (u t).val + f t) j := by
    funext x
    rw [h.velocity_rhs hf ht j x]
    exact (uniqueDiffOn_Icc st t ht).eq_deriv _ (h.velocity_derivative hv d ht j x)
      (pair.momentum t ht j x)
  apply (d t ht k).congr_deriv
  ext j
  change v t k j = (vectorField 1 (u t).val + f t) k j
  have read (a : ℝ → Coeffs) (ha : Rows (Icc s H) 0 a) :
      Interpretation.fourierCoeff (fun x y z => velocity (a t) j (TorusExtraction.point x y z))
        (EndpointConversion.wave k) = a t k j :=
    TorusExtraction.extract _ (ha.component_sum ht j) k
  rw [← read v hv, ← read _ (h.field.add hf), eq]

end APulso
