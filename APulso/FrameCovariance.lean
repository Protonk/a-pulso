import APulso.FrameInput

/-! Translation of an attained path and its projected vector field. -/

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.GlobalControl
open Toromi.Lifetime Toromi.PeriodicStability Toromi.H5Translation Set
noncomputable section

private def encode3 (u : State) : MildState.State :=
  ⟨hilbert3 u, MildState.even_weight (fun k => length k ^ 3)
    (fun k => by rw [MildState.length_neg]) u.property.1⟩

theorem moving_continuous3 (e : Point) (L : ℝ) {g : ℝ → State} {H : ℝ}
    (cg : ContinuousOn (fun x => hilbert3 (g x)) (Icc 0 H)) :
    ContinuousOn (fun x => hilbert3 (moving e L g x)) (Icc 0 H) := by
  have c : ContinuousOn (fun x => encode3 (g x)) (Icc 0 H) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp cg).subtype_mk
        (fun x => (encode3 (g x)).property))
  apply (continuous_subtype_val.comp_continuousOn (continuousOn_drive e c L)).congr
  intro t _
  apply lp.ext
  funext k
  change length k ^ 3 • (moving e L g t).val k =
    (shift ((L*t^2) • e) (encode3 (g t))).val k
  rw [moving_mode, shift_mode, smul_comm]
  rfl

private theorem translate_field (j : Fin 3) (h : ℝ) (a : Coeffs) (k : Lattice) :
    vectorField 1 (translateCoeffs j h a) k =
      H5Translation.character j h k • vectorField 1 a k := by
  rw [vectorField, product_covariant, vectorField, smul_add, one_smul, one_smul]
  unfold PeriodicStability.laplacian translateCoeffs
  rw [smul_comm]

theorem moving_field (e : Point) (L : ℝ) (g : ℝ → State) (t : ℝ) (k : Lattice) :
    vectorField 1 (moving e L g t).val k =
      Complex.exp (Complex.I * (L * t^2 * rate e k : ℝ)) • vectorField 1 (g t).val k := by
  let b := (L*t^2) • e
  have phase (p : Lattice) (z : CVec) :
      H5Translation.character 0 (b 0) p • (H5Translation.character 1 (b 1) p •
        (H5Translation.character 2 (b 2) p • z)) =
      Complex.exp (Complex.I * (L * t^2 * rate e p : ℝ)) • z := by
    simp only [H5Translation.character, smul_smul, ← Complex.exp_add, rate, Fin.sum_univ_three,
      b, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add]
    congr 2
    ring
  have eq : (moving e L g t).val = translateCoeffs 0 (b 0)
      (translateCoeffs 1 (b 1) (translateCoeffs 2 (b 2) (g t).val)) := by
    funext p
    rw [moving_mode]
    exact (phase p _).symm
  rw [eq, translate_field, translate_field, translate_field, phase]

end
end APulso.Frame
