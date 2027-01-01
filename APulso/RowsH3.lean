import APulso.Arc
import APulso.Rapid

/-! The continuity required of the force and of an arc follows from uniform
spatial decay and continuity of the individual Fourier coefficients. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Set

/-- Sum the weighted single rows in the Hilbert space that tests the
prescribed force. The majorant is uniform through both endpoints. -/
theorem Rows.hilbert5_continuous {I : Set ℝ} {u : ℝ → State}
    (h : Rows I 0 (fun t => (u t).val)) :
    ContinuousOn (fun t => hilbert5 (u t)) I := by
  obtain ⟨b,sb,hb⟩ := h.rapid.majorant 5
  let single (k : Lattice) := lp.singleContinuousLinearMap ℝ (fun _ : Lattice => CVec) 2 k
  let term (k : Lattice) (t : ℝ) := single k (length k ^ 5 • (u t).val k)
  have cont (k : Lattice) : ContinuousOn (term k) I :=
    (single k).continuous.comp_continuousOn ((h.cont k).const_smul (length k ^ 5))
  have bound (k : Lattice) (t : ℝ) (ht : t ∈ I) : ‖term k t‖ ≤ b k := by
    unfold term single
    rw [lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num), norm_smul,
      Real.norm_of_nonneg (pow_nonneg (show 0 ≤ length k from norm_nonneg _) 5)]
    exact hb t ht k
  apply (continuousOn_tsum cont sb bound).congr
  intro t _
  exact (lp.hasSum_single (by norm_num) (hilbert5 (u t))).tsum_eq.symm

/-- Lower the same continuous path by two orders for the arc equation. -/
theorem Rows.hilbert3_continuous {s H : ℝ} {u : ℝ → State}
    (h : Rows (Icc s H) 0 (fun t => (u t).val)) :
    ContinuousOn (fun t => hilbert3 (u t)) (Icc s H) :=
  ((GlobalControl.lowerOperator 2).continuous.comp_continuousOn h.hilbert5_continuous).congr
    fun _ _ => (Primitive.lower5 _).symm

end APulso
