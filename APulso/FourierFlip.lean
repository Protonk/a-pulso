import APulso.Wave
import Toromi.HalfPeriod

/-! Reflection of a Fourier solution about a translated origin.
Choose a horizontal translation in quarter turns. -/

namespace APulso.FourierFlip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.StrongRestart Toromi.MaximalFourier Toromi.Lifetime
noncomputable section

variable (R S : ℤ)

def phase (k : Lattice) : ℂ := Complex.I ^ (R*k.1+S*k.2.1 : ℤ)

private theorem phase_unit (k : Lattice) : ‖phase R S k‖ = 1 := by
  simp [phase,norm_zpow]

private theorem phase_neg (k : Lattice) : phase R S (-k) = star (phase R S k) := by
  unfold phase
  change Complex.I ^ (R * -k.1 + S * -k.2.1 : ℤ) = _
  rw [show R * -k.1 + S * -k.2.1 = -(R*k.1+S*k.2.1) by ring, zpow_neg,
    star_zpow₀, ← inv_zpow]
  simp [Complex.inv_I]

private theorem phase_prod (k p : Lattice) : phase R S p * phase R S (k-p) = phase R S k := by
  unfold phase
  rw [← zpow_add₀ Complex.I_ne_zero]
  congr 1
  change R*p.1+S*p.2.1+(R*(k.1-p.1)+S*(k.2.1-p.2.1)) = R*k.1+S*k.2.1
  ring

private theorem flip_twice (k : Lattice) (z : CVec) :
    (-phase R S k) • conjVec ((-phase R S k) • conjVec z) = z := by
  have h := Complex.mul_conj (phase R S k)
  rw [Complex.normSq_eq_norm_sq,phase_unit] at h
  ext i
  simp [conjVec,← mul_assoc,h]

private def flip (k : Lattice) : CVec ≃ₗᵢ[ℝ] CVec where
  toFun z := (-phase R S k) • conjVec z
  invFun z := (-phase R S k) • conjVec z
  left_inv := flip_twice R S k
  right_inv := flip_twice R S k
  map_add' := by intros; ext i; simp [conjVec,mul_add,add_comm]
  map_smul' := by intros; ext i; simp [conjVec,Complex.real_smul,mul_left_comm]
  norm_map' := by
    intro z
    change ‖(-phase R S k) • conjVec z‖ = ‖z‖
    rw [norm_smul,norm_neg,phase_unit,one_mul]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq,conjVec]

private def reflect (a : Coeffs) (k : Lattice) : CVec := flip R S k (a k)

private theorem flip_val (k : Lattice) (v : CVec) :
    flip R S k v = (-phase R S k) • conjVec v := rfl

private theorem conj_inner (k : Lattice) (v : CVec) :
    inner ℂ (freq k) (conjVec v) = star (inner ℂ (freq k) v) := by
  simp [PiLp.inner_apply, freq, conjVec, Fin.sum_univ_three, RCLike.inner_apply, mul_comm]

private theorem legal_flip (a : Coeffs) (h : admissible a) : admissible (reflect R S a) := by
  refine ⟨by simp [reflect,h.1],?_,?_⟩
  · intro k
    ext i
    simp [reflect,flip_val,phase_neg,h.2.1,conjVec]
  · intro k
    simp [reflect,flip_val,inner_smul_right,conj_inner,h.2.2]

private theorem term_flip (a b : Coeffs) (k p : Lattice) :
    advectTerm (reflect R S a) (reflect R S b) k p = flip R S k (advectTerm a b k p) := by
  simp only [advectTerm, reflect,flip_val,inner_smul_right,conj_inner]
  ext i
  simp [conjVec,← phase_prod R S k p]
  ring

private theorem project_flip (k : Lattice) (v : CVec) :
    projection k (flip R S k v) = flip R S k (projection k v) := by
  rw [projection,flip_val,inner_smul_right,conj_inner]
  have real : conjVec (freq k) = freq k := by ext i; fin_cases i <;> simp [conjVec,freq]
  have sub (a b : CVec) : conjVec (a-b) = conjVec a - conjVec b := by
    ext i; simp [conjVec]
  have mul (a : ℂ) (b : CVec) : conjVec (a • b) = star a • conjVec b := by
    ext i; simp [conjVec]
  rw [projection,flip_val,sub,mul,real,smul_sub,star_div₀,smul_smul,mul_div_assoc]
  simp

private theorem rhs_flip (a : Coeffs) (k : Lattice) :
    vectorField 1 (reflect R S a) k = flip R S k (vectorField 1 a k) := by
  have h : bilinear (reflect R S a) (reflect R S a) k = flip R S k (bilinear a a k) := by
    simp only [bilinear,term_flip]
    erw [← (flip R S k).toContinuousLinearEquiv.map_tsum (f := advectTerm a a k)]
    exact project_flip R S k _
  simp only [vectorField,one_smul,h,PeriodicStability.laplacian,reflect,map_add,map_smul]

private def op : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => (flip R S k).toContinuousLinearEquiv.toContinuousLinearMap)
    zero_le_one (fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun z => by change ‖flip R S k z‖ ≤ 1 * ‖z‖; simp))

private theorem op_apply (x : Hilbert) (k : Lattice) :
    op R S x k = flip R S k (x k) := rfl

private theorem op_field (x : Hilbert) : field (op R S x) = reflect R S (field x) := by
  funext k
  simp only [field,PeriodicL2.unweight_apply,op_apply,reflect,map_smul]

private theorem profile_flip (a : Coeffs) (j : ℕ) :
    profile j (reflect R S a) = profile j a := by
  funext k
  simp [profile,reflect]

private theorem preserves (U : ℝ → Hilbert) (t : ℝ) (h : law U t) :
    law (fun r => op R S (U r)) t := by
  obtain ⟨c,c4,⟨sol⟩⟩ := h
  refine ⟨(op R S).continuous.continuousAt.comp c, ?_, ⟨?_⟩⟩
  · simpa only [op_field, sizeAt, profile_flip] using c4
  refine {
    legal := by rw [op_field]; exact legal_flip R S _ sol.legal
    spatial := by simpa only [op_field, regular, profile_flip] using sol.spatial
    du := op R S sol.du
    right := (op R S).hasFDerivAt.comp_hasDerivWithinAt t sol.right
    mode := fun k => ?_
    equation := fun k => ?_ }
  · simp only [op_apply, sol.mode, op_field, PeriodicStability.weighted, reflect, map_smul]
  · simp only [op_apply, sol.equation, op_field, rhs_flip, PeriodicStability.weighted, map_smul]

def Fixed (u : State) : Prop :=
  ∀ k, (-phase R S k) • conjVec (u.val k) = u.val k

theorem coast {u : State} (fixed : Fixed R S u) {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit u) t) :
    Fixed R S (PeriodicIVP.flow.value u t) := by
  have eq : op R S (hilbert3 u) = hilbert3 u := by
    apply Subtype.ext
    funext k
    change flip R S k (length k ^ 3 • u.val k) = length k ^ 3 • u.val k
    rw [map_smul,flip_val,fixed]
  have e := MaximalFourier.invariant MildStrongTime.uniform_local u (op R S)
    (preserves R S) eq ht live
  let out := PeriodicIVP.flow.value u t
  change op R S (hilbert3 out) = hilbert3 out at e
  have un (u : State) : field (hilbert3 u) = u.val :=
    funext (PeriodicL2.unweight_modes u.property.1.1 (fun _ => rfl))
  have f := congrArg field e
  rw [op_field,un] at f
  exact fun k => congrFun f k

end
end APulso.FourierFlip
