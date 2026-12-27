import APulso.TripData
import Toromi.HalfPeriod

namespace APulso.Trip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.StrongRestart Toromi.MaximalFourier Toromi.Lifetime
noncomputable section

private def phase (k : Lattice) : ℂ := Complex.I ^ (2*k.1+k.2.1 : ℤ)

private theorem phase_unit (k : Lattice) : ‖phase k‖ = 1 := by
  simp [phase,norm_zpow]

private theorem phase_neg (k : Lattice) : phase (-k) = star (phase k) := by
  unfold phase
  change Complex.I ^ (2 * -k.1 + -k.2.1 : ℤ) = _
  rw [show 2 * -k.1 + -k.2.1 = -(2*k.1+k.2.1) by ring, zpow_neg,
    star_zpow₀, ← inv_zpow]
  simp [Complex.inv_I]

private theorem phase_prod (k p : Lattice) : phase p * phase (k-p) = phase k := by
  unfold phase
  rw [← zpow_add₀ Complex.I_ne_zero]
  congr 1
  change 2*p.1+p.2.1+(2*(k.1-p.1)+(k.2.1-p.2.1)) = 2*k.1+k.2.1
  ring

private theorem flip_twice (k : Lattice) (z : CVec) :
    (-phase k) • conjVec ((-phase k) • conjVec z) = z := by
  have h := Complex.mul_conj (phase k)
  rw [Complex.normSq_eq_norm_sq,phase_unit] at h
  ext i
  simp [conjVec,← mul_assoc,h]

private def flip (k : Lattice) : CVec ≃ₗᵢ[ℝ] CVec where
  toFun z := (-phase k) • conjVec z
  invFun z := (-phase k) • conjVec z
  left_inv := flip_twice k
  right_inv := flip_twice k
  map_add' := by intros; ext i; simp [conjVec,mul_add,add_comm]
  map_smul' := by intros; ext i; simp [conjVec,Complex.real_smul,mul_left_comm]
  norm_map' := by
    intro z
    change ‖(-phase k) • conjVec z‖ = ‖z‖
    rw [norm_smul,norm_neg,phase_unit,one_mul]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq,conjVec]

private def reflect (a : Coeffs) (k : Lattice) : CVec := flip k (a k)

private theorem flip_val (k : Lattice) (v : CVec) :
    flip k v = (-phase k) • conjVec v := rfl

private theorem conj_inner (k : Lattice) (v : CVec) :
    inner ℂ (freq k) (conjVec v) = star (inner ℂ (freq k) v) := by
  simp [PiLp.inner_apply, freq, conjVec, Fin.sum_univ_three, RCLike.inner_apply, mul_comm]

private theorem legal_flip (a : Coeffs) (h : admissible a) : admissible (reflect a) := by
  refine ⟨by simp [reflect,h.1],?_,?_⟩
  · intro k
    ext i
    simp [reflect,flip_val,phase_neg,h.2.1,conjVec]
  · intro k
    simp [reflect,flip_val,inner_smul_right,conj_inner,h.2.2]

private theorem term_flip (a b : Coeffs) (k p : Lattice) :
    advectTerm (reflect a) (reflect b) k p = flip k (advectTerm a b k p) := by
  simp only [advectTerm, reflect,flip_val,inner_smul_right,conj_inner]
  ext i
  simp [conjVec,← phase_prod k p]
  ring

private theorem project_flip (k : Lattice) (v : CVec) :
    projection k (flip k v) = flip k (projection k v) := by
  rw [projection,flip_val,inner_smul_right,conj_inner]
  have real : conjVec (freq k) = freq k := by ext i; fin_cases i <;> simp [conjVec,freq]
  have sub (a b : CVec) : conjVec (a-b) = conjVec a - conjVec b := by
    ext i; simp [conjVec]
  have mul (a : ℂ) (b : CVec) : conjVec (a • b) = star a • conjVec b := by
    ext i; simp [conjVec]
  rw [projection,flip_val,sub,mul,real,smul_sub,star_div₀,smul_smul,mul_div_assoc]
  simp

private theorem rhs_flip (a : Coeffs) (k : Lattice) :
    vectorField 1 (reflect a) k = flip k (vectorField 1 a k) := by
  have h : bilinear (reflect a) (reflect a) k = flip k (bilinear a a k) := by
    simp only [bilinear,term_flip]
    erw [← (flip k).toContinuousLinearEquiv.map_tsum (f := advectTerm a a k)]
    exact project_flip k _
  simp only [vectorField,one_smul,h,PeriodicStability.laplacian,reflect,map_add,map_smul]

private def op : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => (flip k).toContinuousLinearEquiv.toContinuousLinearMap)
    zero_le_one (fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun z => by change ‖flip k z‖ ≤ 1 * ‖z‖; simp))

private theorem op_apply (x : Hilbert) (k : Lattice) :
    op x k = flip k (x k) := rfl

private theorem op_field (x : Hilbert) : field (op x) = reflect (field x) := by
  funext k
  simp only [field,PeriodicL2.unweight_apply,op_apply,reflect,map_smul]

private theorem profile_flip (a : Coeffs) (j : ℕ) :
    profile j (reflect a) = profile j a := by
  funext k
  simp [profile,reflect]

private theorem preserves (U : ℝ → Hilbert) (t : ℝ) (h : law U t) :
    law (fun r => op (U r)) t := by
  obtain ⟨c,c4,⟨sol⟩⟩ := h
  refine ⟨op.continuous.continuousAt.comp c, ?_, ⟨?_⟩⟩
  · simpa only [op_field, sizeAt, profile_flip] using c4
  refine {
    legal := by rw [op_field]; exact legal_flip _ sol.legal
    spatial := by simpa only [op_field, regular, profile_flip] using sol.spatial
    du := op sol.du
    right := op.hasFDerivAt.comp_hasDerivWithinAt t sol.right
    mode := fun k => ?_
    equation := fun k => ?_ }
  · simp only [op_apply, sol.mode, op_field, PeriodicStability.weighted, reflect, map_smul]
  · simp only [op_apply, sol.equation, op_field, rhs_flip, PeriodicStability.weighted, map_smul]

private theorem wave_fixed (p : Wave.Mode) (h : phase p.k = -1) (x : ℝ) (k : Lattice) :
    flip k ((Wave.cosine p x).val k) = (Wave.cosine p x).val k := by
  change flip k (Wave.rows p ((x:ℂ)/2) k) = _
  change _ = Wave.rows p ((x:ℂ)/2) k
  have mul (a : ℂ) (b : CVec) : conjVec (a • b) = star a • conjVec b := by
    ext i; simp [conjVec]
  by_cases hp : k = p.k
  · rw [hp,Wave.rows_pos,flip_val,mul,p.real,h]
    simp
  by_cases hn : k = -p.k
  · rw [hn,Wave.rows_neg,flip_val,mul,p.real,phase_neg,h]
    simp
  rw [Wave.rows_off _ _ (by simp [hp,hn]),map_zero]

private theorem data_fixed (A ε : ℝ) :
    op (hilbert3 (initial A ε)) = hilbert3 (initial A ε) := by
  apply Subtype.ext
  funext k
  change flip k (length k ^ 3 • (initial A ε).val k) = length k ^ 3 • (initial A ε).val k
  rw [map_smul]
  change length k ^ 3 • flip k ((Wave.cosine shear A).val k + (Wave.cosine kick ε).val k) =
    length k ^ 3 • ((Wave.cosine shear A).val k + (Wave.cosine kick ε).val k)
  rw [map_add,wave_fixed shear _ A k,wave_fixed kick _ ε k]
  · norm_num [phase,kick,Complex.I_sq]
  · norm_num [phase,shear,Complex.I_sq]

theorem kick_real (A ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit (initial A ε)) t) :
    ((PeriodicIVP.flow.value (initial A ε) t).val kick.k 1).im = 0 := by
  have eq := MaximalFourier.invariant MildStrongTime.uniform_local (initial A ε) op
    preserves (data_fixed A ε) ht live
  let out := PeriodicIVP.flow.value (initial A ε) t
  change op (hilbert3 out) = hilbert3 out at eq
  have un (u : State) : field (hilbert3 u) = u.val :=
    funext (PeriodicL2.unweight_modes u.property.1.1 (fun _ => rfl))
  have f := congrArg field eq
  rw [op_field,un] at f
  have e := congrFun f kick.k
  rw [reflect,flip_val,show phase kick.k = -1 by norm_num [phase,kick,Complex.I_sq],
    neg_neg,one_smul] at e
  have r := congrArg (fun v : CVec => (v 1).im) e
  simp [conjVec] at r
  change (out.val kick.k 1).im = 0
  linarith

end
end APulso.Trip
