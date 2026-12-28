import Toromi.LifetimeLatticeBound
import APulso.Arc

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

private def raw (k p : Lattice) (x y : Hilbert) : CVec :=
  advectTerm (PeriodicL2.unweight x) (PeriodicL2.unweight y) k p

private def term (k p : Lattice) : Hilbert →ₗ[ℝ] Hilbert →ₗ[ℝ] CVec :=
  LinearMap.mk₂ ℝ (raw k p)
    (by intros; simp [raw, advectTerm, inner_add_right, mul_add, add_smul])
    (by intros; simp [raw, advectTerm, ← Complex.coe_smul, inner_smul_right, smul_smul, mul_left_comm])
    (by intros; simp [raw, advectTerm, smul_add])
    (by intros; simp [raw, advectTerm]; rw [smul_comm])

private def cost (k p : Lattice) :=
  1 / length p ^ 4 + 1 / length (k-p) ^ 4

private theorem price (p q : Lattice) :
    (length p ^ 3)⁻¹ * (length q * (length q ^ 3)⁻¹) ≤
      1 / length p ^ 4 + 1 / length q ^ 4 := by
  by_cases hp : p = 0
  · simp [hp,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  by_cases hq : q = 0
  · simp [hq,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  have a := frequency_gap hp
  have b := frequency_gap hq
  have ap : 0 < length p := by linarith
  have bp : 0 < length q := by linarith
  rcases le_total (length p) (length q) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    field_simp
    nlinarith
  · apply le_add_of_nonneg_of_le (by positivity)
    field_simp
    nlinarith [pow_le_pow_left₀ bp.le h 3, pow_le_pow_right₀ b (by decide : 2 ≤ 3)]

private theorem bound (k p : Lattice) (x y : Hilbert) :
    ‖term k p x y‖ ≤ cost k p * ‖x‖ * ‖y‖ := by
  have mode (z : Hilbert) (j : Lattice) :
      ‖PeriodicL2.unweight z j‖ ≤ (length j ^ 3)⁻¹ * ‖z‖ := by
    have hj : 0 ≤ length j := norm_nonneg _
    rw [PeriodicL2.unweight_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by change 0 ≤ (length j ^ 3)⁻¹; positivity)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) z j) (by change 0 ≤ (length j ^ 3)⁻¹; positivity)
  have fq (q : Lattice) : ‖freq q‖ = length q := by
    simp [freq,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,Complex.norm_intCast]
  change ‖raw k p x y‖ ≤ _
  rw [raw,advectTerm,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul]
  refine (mul_le_mul (norm_inner_le_norm ..) (mode y (k-p)) (norm_nonneg _) (by positivity)).trans ?_
  rw [fq]
  have h := mode x p
  have l : 0 ≤ length (k-p) := norm_nonneg _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h l) (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (price p (k-p))
    (norm_nonneg x)) (norm_nonneg y) using 1
  · ring
  · rfl

private def pair (k p : Lattice) := (term k p).mkContinuous₂ (cost k p) (bound k p)

private theorem cost_sum (k : Lattice) : Summable (cost k) := by
  have s := LatticeBound.summable_inverse_fourth
  have a : Summable ((fun p => 1 / length p ^ 4) ∘ (Equiv.subLeft k)) :=
    (Equiv.subLeft k).summable_iff.mpr s
  exact s.add a

private theorem pair_bound (k p : Lattice) : ‖pair k p‖ ≤ cost k p := by
  exact LinearMap.mkContinuous₂_norm_le (term k p) (C := cost k p)
    (by unfold cost; positivity) (bound k p)

def retained (P : Lattice → Prop) [DecidablePred P] (u : Coeffs) (p : Lattice) :
    CVec := if P p then u p else 0

private def kept (P : Lattice → Prop) (k : Lattice) := {p | P p ∧ P (k-p)}

private theorem kept_sum (P : Lattice → Prop) (k : Lattice) :
    Summable (fun p : kept P k => pair k p) := by
  exact Summable.of_norm_bounded (f := fun p : kept P k => pair k p)
    ((cost_sum k).comp_injective (Subtype.val_injective (p := kept P k))) (fun p => pair_bound k p)

private def row (P : Lattice → Prop) (k : Lattice) :
    Hilbert →L[ℝ] Hilbert →L[ℝ] CVec := ∑' p : kept P k, pair k p

private theorem row_eq (P : Lattice → Prop) (k : Lattice) (x y : Hilbert) :
    row P k x y = ∑' p : kept P k, raw k p x y := by
  have a := (ContinuousLinearMap.apply ℝ (Hilbert →L[ℝ] CVec) x).hasSum
    (kept_sum P k).hasSum
  exact ((ContinuousLinearMap.apply ℝ CVec y).hasSum a).tsum_eq.symm

private def project (k : Lattice) : CVec →L[ℝ] CVec :=
  LinearMap.mkContinuous
    { toFun := projection k
      map_add' := by intros; simp [projection,inner_add_right,add_div,add_smul]; abel
      map_smul' := by
        intros
        simp [projection, ← Complex.coe_smul, inner_smul_right, smul_sub, smul_smul,
          mul_div_assoc] }
    1 (by intro z; rw [one_mul]; exact LocalH3.projection_norm k z)

private theorem row_modes (P : Lattice → Prop) [DecidablePred P] (k : Lattice) (x y : Hilbert) (a b : Coeffs)
    (hx : ⇑(PeriodicL2.unweight x) = a) (hy : ⇑(PeriodicL2.unweight y) = b) :
    project k (row P k x y) = bilinear (retained P a) (retained P b) k := by
  rw [row_eq]
  change projection k _ = _
  unfold bilinear
  congr 1
  rw [tsum_subtype (kept P k) (fun p => raw k p x y)]
  apply tsum_congr
  intro p
  by_cases hp : P p <;> by_cases hq : P (k-p) <;>
    simp [Set.indicator,kept,retained,hp,hq,raw,hx,hy,advectTerm]

private theorem modes (u : State) : ⇑(PeriodicL2.unweight (hilbert3 u)) = u.val :=
  funext (PeriodicL2.unweight_modes u.property.1.1 (fun _ => rfl))

theorem retained_cont (P : Lattice → Prop) [DecidablePred P] (u : State) (k : Lattice)
    {T : ℝ} (live : T ∈ (flowPrefix u).attained) :
    ContinuousOn (fun t => bilinear (retained P (PeriodicIVP.flow.value u t).val)
      (retained P (PeriodicIVP.flow.value u t).val) k) (Icc 0 T) := by
  have c := PeriodicIVP.flow.continuous3 u T live.1 live.2
  have r := (project k).continuous.comp_continuousOn
    (((row P k).continuous.comp_continuousOn c).clm_apply c)
  exact r.congr (fun t _ => (row_modes P k _ _ _ _ (modes _) (modes _)).symm)

theorem retained_deriv_at (P : Lattice → Prop) [DecidablePred P] (a : State) (k : Lattice)
    {s : ℝ} (live : s ∈ (flowPrefix a).attained) :
    let u := PeriodicIVP.flow.value a s
    HasDerivWithinAt (fun t => bilinear (retained P (PeriodicIVP.flow.value a t).val)
      (retained P (PeriodicIVP.flow.value a t).val) k)
      (bilinear (retained P (vectorField 1 u.val)) (retained P u.val) k +
        bilinear (retained P u.val) (retained P (vectorField 1 u.val)) k)
      (Ici s) s := by
  let u := PeriodicIVP.flow.value a s
  have d := PeriodicIVP.flow.equation a s live.1 live.2
  have b0 := (MildState.product_admissible u.property.1 u.property.1
    (convolution_converges (lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2)
      (lower_order u.property.1.1 (by decide : 1 ≤ 5) u.property.2))).1
  have v0 : vectorField 1 u.val 0 = 0 := by
    simp [vectorField,PeriodicStability.laplacian,u.property.1.1,b0]
  have vel : ⇑(PeriodicL2.unweight d.du) = vectorField 1 u.val :=
    funext (PeriodicL2.unweight_modes v0 d.equation)
  have h := ((row P k).hasFDerivAt.comp_hasDerivWithinAt s d.right).clm_apply d.right
  have r := (project k).hasFDerivAt.comp_hasDerivWithinAt s h
  simp only [Function.comp_def, map_add, row_modes P _ _ _ _ _ (modes _) (modes _),
    row_modes P _ _ _ _ _ vel (modes _), row_modes P _ _ _ _ _ (modes _) vel] at r
  exact r

theorem retained_deriv (P : Lattice → Prop) [DecidablePred P] (u : State) (k : Lattice) :
    HasDerivWithinAt (fun t => bilinear (retained P (PeriodicIVP.flow.value u t).val)
      (retained P (PeriodicIVP.flow.value u t).val) k)
      (bilinear (retained P (vectorField 1 u.val)) (retained P u.val) k + bilinear (retained P u.val) (retained P (vectorField 1 u.val)) k)
      (Ici 0) 0 := by
  simpa only [PeriodicIVP.flow.initial] using
    retained_deriv_at P u k ⟨le_rfl,PeriodicIVP.flow.positive u⟩

theorem nonlinear_deriv (u : State) (k : Lattice) :
    HasDerivWithinAt (fun t => bilinear (PeriodicIVP.flow.value u t).val
      (PeriodicIVP.flow.value u t).val k)
      (bilinear (vectorField 1 u.val) u.val k + bilinear u.val (vectorField 1 u.val) k)
      (Ici 0) 0 := by
  have all (v : Coeffs) : retained (fun _ => True) v = v := by funext p; simp [retained]
  simpa only [all] using retained_deriv (fun _ => True) u k

theorem field_deriv (u : State) (k : Lattice) :
    HasDerivWithinAt (fun t => vectorField 1 (PeriodicIVP.flow.value u t).val k)
      (laplacian (vectorField 1 u.val) k +
        (bilinear (vectorField 1 u.val) u.val k + bilinear u.val (vectorField 1 u.val) k))
      (Ici 0) 0 := by
  have d := OpeningWeight.coefficient_right PeriodicIVP.flow u k le_rfl
    (PeriodicIVP.flow.positive u)
  rw [PeriodicIVP.flow.initial] at d
  simp only [vectorField, one_smul, PeriodicStability.laplacian] at *
  exact (d.const_smul (-(length k)^2 : ℝ)).add (nonlinear_deriv u k)

end
end APulso.Trip
