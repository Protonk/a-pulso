import APulso.Arc
import APulso.Incoming

/-! Keep the full tensor of two velocity rows. Its Hilbert–Schmidt norm
measures their product before any contraction or pressure projection. -/

namespace APulso.PairDuhamel
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Set Real Brocot
noncomputable section

abbrev Tensor := EuclideanSpace ℂ (Fin 3 × Fin 3)

/-- Both factors are unmodified complex coefficients. -/
def tensor : CVec →L[ℝ] CVec →L[ℝ] Tensor :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun x y : CVec =>
      (WithLp.toLp 2 (fun i : Fin 3 × Fin 3 => x i.1 * y i.2) : Tensor))
      (by intros; ext; simp [add_mul])
      (by intros; ext; simp [Complex.real_smul, mul_assoc])
      (by intros; ext; simp [mul_add])
      (by intros; ext; simp [Complex.real_smul, mul_left_comm])))

theorem tensor_apply (x y : CVec) (ij : Fin 3 × Fin 3) :
    tensor x y ij = x ij.1 * y ij.2 := rfl

theorem tensor_norm (x y : CVec) : ‖tensor x y‖ = ‖x‖ * ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [tensor_apply, norm_mul, mul_pow]

def insertBoth (u : State) (g : Coeffs) (p q : Lattice) : Tensor :=
  tensor (g p) (u.val q) + tensor (u.val p) (g q)

def nonlinear (v : ℝ → State) (s : ℝ) : Coeffs := bilinear (v s).val (v s).val

variable {v : ℝ → State} {f : ℝ → Coeffs} {L U a b t : ℝ}

/-- Use the entire equation in each slot, including when the two keys coincide. -/
theorem rate (h : Arc v f L U) (ht : t ∈ Ico L U) (p q : Lattice) :
    HasDerivWithinAt (fun s => tensor ((v s).val p) ((v s).val q))
      (insertBoth (v t) (nonlinear v t) p q + insertBoth (v t) (f t) p q -
        (length p ^ 2 + length q ^ 2) • tensor ((v t).val p) ((v t).val q)) (Ici t) t := by
  apply (tensor.hasDerivWithinAt_of_bilinear (h.equation t ht p) (h.equation t ht q)).congr_deriv
  simp only [insertBoth, nonlinear, vectorField, PeriodicStability.laplacian,
    one_smul, map_add, map_smul, add_apply, smul_apply]
  module

private theorem row_cont (h : Arc v f L U) (q : Lattice) :
    ContinuousOn (fun s => (v s).val q) (Icc L U) := by
  let get := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 q).comp PeriodicL2.unweight
  apply (get.continuous.comp_continuousOn h.regular).congr
  intro s _
  exact (PeriodicL2.unweight_modes (E := hilbert3 (v s))
    (v s).property.1.1 (fun _ => rfl) q).symm

theorem nonlinear_cont (h : Arc v f L U) (q : Lattice) :
    ContinuousOn (fun s => nonlinear v s q) (Icc L U) := by
  have cm : ContinuousOn (fun s => mild (v s)) (Icc L U) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr h.regular
  have c := (MildEquation.continuous_force q).comp_continuousOn cm
  apply ((continuousOn_const (c := (length q^3)⁻¹)).fun_smul c).congr
  intro s _
  simp only [nonlinear, Function.comp_apply, MildEquation.force_mode, raw_mild,
    PeriodicStability.weighted]
  by_cases hq : q = 0
  · simp [hq, (Brocot.nonlinear_legal (v s)).1]
  exact (inv_smul_smul₀ (pow_ne_zero 3 (zero_lt_one.trans_le (frequency_gap hq)).ne') _).symm

/-- The response to g entering once in each of the two slots. -/
def response (v : ℝ → State) (g : ℝ → Coeffs) (p q : Lattice) (a b : ℝ) : Tensor :=
  ∫ s in a..b, exp (-(length p ^ 2 + length q ^ 2) * (b-s)) • insertBoth (v s) (g s) p q

/-- The two responses are separate integrals along the same solution. The
right derivative is used only in the interior of the comparison interval. -/
theorem duhamel (h : Arc v f L U) (cf : ∀ k, ContinuousOn (fun s => f s k) (Icc L U))
    (la : L ≤ a) (ab : a ≤ b) (bu : b ≤ U) (p q : Lattice) :
    tensor ((v b).val p) ((v b).val q) =
      exp (-(length p ^ 2 + length q ^ 2) * (b-a)) • tensor ((v a).val p) ((v a).val q) +
      response v (nonlinear v) p q a b + response v f p q a b := by
  let μ := length p ^ 2 + length q ^ 2
  let w (s : ℝ) := exp (-μ * (b-s))
  let z (s : ℝ) := tensor ((v s).val p) ((v s).val q)
  let F (g : ℝ → Coeffs) (s : ℝ) := w s • insertBoth (v s) (g s) p q
  have cw : ContinuousOn w (Icc L U) := by unfold w; fun_prop
  have cz : ContinuousOn z (Icc L U) :=
    (tensor.continuous.comp_continuousOn (row_cont h p)).clm_apply (row_cont h q)
  have int (g : ℝ → Coeffs) (cg : ∀ k, ContinuousOn (fun s => g s k) (Icc L U)) :
      IntervalIntegrable (F g) MeasureTheory.volume a b := by
    have c := ((tensor.continuous.comp_continuousOn (cg p)).clm_apply (row_cont h q)).add
      ((tensor.continuous.comp_continuousOn (row_cont h p)).clm_apply (cg q))
    exact ((cw.fun_smul c).mono (Icc_subset_Icc la bu)).intervalIntegrable_of_Icc ab
  have iB := int _ (nonlinear_cont h)
  have ig := int _ cf
  have d (s) (hs : s ∈ Ioo a b) :
      HasDerivWithinAt (fun x => w x • z x) (F (nonlinear v) s + F f s) (Ioi s) s := by
    have dw : HasDerivAt w (w s * μ) s := by
      simpa [w] using (((hasDerivAt_id' s).const_sub b).const_mul (-μ)).exp
    apply (dw.hasDerivWithinAt.smul
      (rate h ⟨la.trans hs.1.le, hs.2.trans_le bu⟩ p q)).Ioi_of_Ici.congr_deriv
    unfold F μ
    module
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ab
    ((cw.fun_smul cz).mono (Icc_subset_Icc la bu)) d (iB.add ig)
  rw [intervalIntegral.integral_add iB ig, show w b = 1 by simp [w], one_smul] at eq
  change z b = w a • z a + (∫ s in a..b, F (nonlinear v) s) + ∫ s in a..b, F f s
  rw [add_assoc, eq, add_sub_cancel]

/-- Retain cancellation between the heat term and the nonlinear response.
Omitting the explicit force integral costs at most the two mixed products. -/
theorem force_error (h : Arc v f L U) (cf : ∀ k, ContinuousOn (fun s => f s k) (Icc L U))
    (la : L ≤ a) (ab : a ≤ b) (bu : b ≤ U) (p q : Lattice) :
    let w (s : ℝ) := exp (-(length p ^ 2 + length q ^ 2) * (b-s))
    |‖(v b).val p‖ * ‖(v b).val q‖ -
      ‖w a • tensor ((v a).val p) ((v a).val q) + response v (nonlinear v) p q a b‖| ≤
    ∫ s in a..b, w s * (‖f s p‖ * ‖(v s).val q‖ + ‖(v s).val p‖ * ‖f s q‖) := by
  intro w
  rw [← tensor_norm, duhamel h cf la ab bu]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [add_sub_cancel_left, response]
  apply intervalIntegral.norm_integral_le_of_norm_le ab
  · refine MeasureTheory.ae_of_all _ fun s _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, insertBoth]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (norm_add_le _ _).trans_eq (by rw [tensor_norm, tensor_norm])
  have cw : ContinuousOn w (Icc L U) := by unfold w; fun_prop
  have c := ((cf p).norm.mul (row_cont h q).norm).add ((row_cont h p).norm.mul (cf q).norm)
  exact ((cw.mul c).mono (Icc_subset_Icc la bu)).intervalIntegrable_of_Icc ab

end
end APulso.PairDuhamel
