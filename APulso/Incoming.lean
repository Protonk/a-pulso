import APulso.PairMotion

/-! What the squared magnitude of the nonlinear input tells us about
the instantaneous motion of a single pair. All sums use signed keys. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Finset
open scoped InnerProductSpace
noncomputable section

theorem nonlinear_legal (u : State) : admissible (bilinear u.val u.val) :=
  MildState.product_admissible u.property.1 u.property.1
    (convolution_converges (lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2)
      (lower_order u.property.1.1 (by decide : 1 ≤ 5) u.property.2))

theorem mirror_norm {f : Coeffs} (hf : admissible f) (k : Lattice) :
    ‖f (-k)‖ = ‖f k‖ := by
  rw [hf.2.1]; simp [conjVec,EuclideanSpace.norm_eq]

def motionEffect (u : State) (k : Lattice) :=
  effect u k (vectorField 1 u.val)

def motionWork (u : State) (k : Lattice) :=
  ‖bilinear u.val u.val k‖ ^ 2 - length k ^ 2 * rowWork u k

private theorem field_eq (u : State) (k : Lattice) :
    vectorField 1 u.val k = bilinear u.val u.val k - length k ^ 2 • u.val k := by
  simp [vectorField,PeriodicStability.laplacian,sub_eq_add_neg,add_comm]

theorem motionWork_inner (u : State) (k : Lattice) :
    motionWork u k = (inner ℂ (vectorField 1 u.val k) (bilinear u.val u.val k)).re := by
  rw [field_eq,inner_sub_left,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
    Complex.sub_re,Complex.re_ofReal_mul]
  exact congrArg (· - length k ^ 2 * rowWork u k)
    (inner_self_eq_norm_sq (𝕜 := ℂ) (bilinear u.val u.val k)).symm

theorem motionWork_gain (u : State) (k : Lattice) :
    motionWork u k = ‖vectorField 1 u.val k‖ ^ 2 + length k ^ 2 * gain u k := by
  rw [field_eq,norm_sub_sq (𝕜 := ℂ),norm_smul,Real.norm_of_nonneg (sq_nonneg _),
    RCLike.re_to_complex,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    ← inner_conj_symm,Complex.conj_re]
  unfold motionWork gain rowWork
  ring

theorem motionEffect_sum (u : State) (k : Lattice) :
    HasSum (motionEffect u k) (-2 * motionWork u k) := by
  rw [motionWork_inner]
  exact effect_sum u k (field_legal u)

/-- Sum of squares of the bounds for the ordered contributions to B_k.
Here q is the transported row and k-q the transporting row. -/
def inputSquares (u : State) (k : Lattice) :=
  ∑' q, profile 1 u.val q ^ 2 * ‖u.val (k-q)‖ ^ 2

theorem inputSquares_nn (u : State) (k : Lattice) : 0 ≤ inputSquares u k :=
  tsum_nonneg fun _ => by positivity

theorem input_pairs_sum (u : State) :
    HasSum (fun z : Lattice × Lattice =>
      profile 1 u.val z.2 ^ 2 * ‖u.val (z.1-z.2)‖ ^ 2) (energy u * slopeSize u) := by
  have x : HasSum (fun p => ‖u.val p‖ ^ 2) (energy u) := by
    simpa [profile,energy_eq] using squares u 0 (by decide)
  have y := squares u 1 (by decide)
  rw [mul_comm,←x.tsum_eq,show slopeSize u = _ from y.tsum_eq.symm,
    tsum_mul_tsum_of_summable_norm y.summable.norm x.summable.norm]
  exact TorusSeries.routes.hasSum_iff.mpr
    (summable_mul_of_summable_norm y.summable.norm x.summable.norm).hasSum

theorem inputSquares_sum (u : State) : HasSum (inputSquares u) (energy u * slopeSize u) :=
  (input_pairs_sum u).prod_fiberwise fun k => ((input_pairs_sum u).summable.prod_factor k).hasSum

theorem inputSquares_bound (u : State) (k : Lattice) (S : Finset Lattice) :
    (∑ q ∈ S, profile 1 u.val q ^ 2 * ‖u.val (k-q)‖ ^ 2) ≤ inputSquares u k :=
  ((input_pairs_sum u).summable.prod_factor k).sum_le_tsum S fun _ _ => by positivity

theorem inputSquares_neg (u : State) (k : Lattice) :
    inputSquares u (-k) = inputSquares u k := by
  unfold inputSquares
  conv_lhs => rw [← (Equiv.neg Lattice).tsum_eq]
  apply tsum_congr
  intro q
  have neg := mirror_norm u.property.1
  change profile 1 u.val (-q) ^ 2 * ‖u.val (-k - -q)‖ ^ 2 = _
  rw [show -k - -q = -(k-q) by abel,neg,profile,profile,neg,MildState.length_neg]

def incoming (u : State) (k q : Lattice) : CVec :=
  projection k (advectTerm u.val u.val k (k-q))

theorem incoming_sum (u : State) (k : Lattice) :
    HasSum (incoming u k) (bilinear u.val u.val k) := by
  let P : CVec →L[ℝ] CVec := LinearMap.mkContinuous
    { toFun := projection k
      map_add' := by intros; simp [projection,inner_add_right,add_div,add_smul]; abel
      map_smul' := by intros; simp [projection, ← Complex.coe_smul, inner_smul_right,
        smul_sub, smul_smul,mul_div_assoc] }
    1 (by intro v; rw [one_mul]; exact LocalH3.projection_norm k v)
  have c := convolution_converges (lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2)
    (lower_order u.property.1.1 (by decide : 1 ≤ 5) u.property.2)
  exact P.hasSum ((Equiv.subLeft k).hasSum_iff.mpr (c k).hasSum)

theorem incoming_bound (u : State) (k q : Lattice) :
    ‖incoming u k q‖ ^ 2 ≤ profile 1 u.val q ^ 2 * ‖u.val (k-q)‖ ^ 2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (LocalH3.projection_norm _ _).trans ?_
  have fq : ‖freq q‖ = length q := by
    simp [freq,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,Complex.norm_intCast]
  rw [advectTerm,sub_sub_cancel,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,
    profile,pow_one,mul_right_comm]
  have h := norm_inner_le_norm (𝕜 := ℂ) (freq q) (u.val (k-q))
  rw [fq] at h
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem incoming_sq_sum (u : State) (k : Lattice) :
    Summable (fun q => ‖incoming u k q‖ ^ 2) ∧
    ∑' q, ‖incoming u k q‖ ^ 2 ≤ inputSquares u k := by
  have s := (input_pairs_sum u).summable.prod_factor k
  have t := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (incoming_bound u k) s
  exact ⟨t,t.tsum_le_tsum (incoming_bound u k) s⟩

theorem abs_list (f : Lattice → ℝ) (S : Finset Lattice) :
    (∑ q ∈ S, |f q|) ^ 2 ≤ S.card * ∑ q ∈ S, f q ^ 2 := by
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun q => |f q|)

theorem incoming_list (u : State) (k : Lattice) (S : Finset Lattice) :
    (∑ q ∈ S, ‖incoming u k q‖) ^ 2 ≤ S.card * inputSquares u k := by
  have h := incoming_sq_sum u k
  have a := abs_list (fun q => ‖incoming u k q‖) S
  simp only [abs_norm] at a
  exact a.trans (mul_le_mul_of_nonneg_left
    ((h.1.sum_le_tsum S fun _ _ => sq_nonneg _).trans h.2) (Nat.cast_nonneg _))

end
end APulso.Brocot
