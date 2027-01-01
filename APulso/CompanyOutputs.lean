import APulso.SupplyConvolution

/-! Weighted output counts for the nonlinear term. Split the ordered
inputs at the frequency of the transporting key. The other key already
carries one derivative in the incoming work estimate. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot Finset Filter
noncomputable section

private def slopePair (w : State) (i q : Lattice) : ℝ :=
  profile 1 w.val q ^ 2 * profile 1 w.val (i-q) ^ 2

private theorem slopePair_nn (w : State) (i q : Lattice) : 0 ≤ slopePair w i q :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem slopePair_sum (w : State) :
    HasSum (fun z : Lattice × Lattice => slopePair w z.1 z.2) (slopeSize w ^ 2) := by
  have h : HasSum (fun q => (length q * ‖w.val q‖)^2) (slopeSize w) := by
    simpa only [profile,pow_one,slopeSize] using squares w 1 (by decide)
  simpa only [slopePair,profile,pow_one,sq (slopeSize w)] using SupplyConvolution.pairs h h

/-- Short transporting inputs cost a sum of reciprocal squared lengths. -/
private theorem short_outputs (w : State) (i : Lattice) {R : ℝ} (rp : 0 < R)
    (S : Finset Lattice) (short : ∀ q ∈ S, length (i-q) ≤ R) :
    (∑ q ∈ S, ‖incoming w i q‖)^2 ≤ 26*R * ∑' q, slopePair w i q := by
  have sub : S.image (Equiv.subLeft i) ⊆ cube ⌊R⌋₊ := by
    intro k hk
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    exact (mem_cube _ _).mpr (Nat.le_floor ((radius_le _).trans (short q hq)))
  have cost : (∑ k ∈ S.image (Equiv.subLeft i), (length k)⁻¹ ^ 2) ≤ 26*R :=
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans
      ((low_sum _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le rp.le) (by norm_num)))
  rw [sum_image (Equiv.subLeft i).injective.injOn] at cost
  have conv : Summable (slopePair w i) := (slopePair_sum w).summable.prod_factor i
  refine le_trans ?_ (mul_le_mul cost (conv.sum_le_tsum S fun q _ => slopePair_nn ..)
    (sum_nonneg fun _ _ => slopePair_nn ..) (by positivity))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => sq_nonneg _)
    (fun _ _ => slopePair_nn ..)
  intro q _
  refine (incoming_bound w i q).trans_eq ?_
  simp only [slopePair,Equiv.subLeft_apply,profile,pow_one]
  by_cases z : i-q = 0
  · simp [z,w.property.1.1]
  have pos := zero_lt_one.trans_le (frequency_gap z)
  field_simp

/-- A long transporting input pays one derivative of its own. -/
private theorem long_outputs (w : State) (i : Lattice) {R : ℝ} (rp : 0 < R)
    (S : Finset Lattice) (high : ∀ q ∈ S, R ≤ length (i-q)) :
    (∑ q ∈ S, ‖incoming w i q‖)^2 ≤ slopeSize w ^ 2 / R^2 := by
  have h : HasSum (fun q => profile 1 w.val q ^ 2) (slopeSize w) := squares w 1 (by decide)
  have rev : HasSum (fun q => profile 1 w.val (i-q) ^ 2) (slopeSize w) :=
    (Equiv.subLeft i).hasSum_iff.mpr h
  rw [le_div_iff₀' (sq_pos_of_pos rp),← mul_pow,mul_sum,sq (slopeSize w)]
  refine le_trans ?_ (mul_le_mul
    ((h.summable.sum_le_tsum S fun _ _ => sq_nonneg _).trans_eq h.tsum_eq)
    ((rev.summable.sum_le_tsum S fun _ _ => sq_nonneg _).trans_eq rev.tsum_eq)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
  intro q hq
  rw [mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ rp.le (high q hq) 2) (incoming_bound w i q)
    (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  simp only [profile,pow_one,mul_pow]
  rw [mul_left_comm]

private theorem output_row (w : State) (i : Lattice) {R : ℝ} (rp : 0 < R) :
    ‖bilinear w.val w.val i‖^2 ≤ 52*R * (∑' q, slopePair w i q) + 2*(slopeSize w ^ 2 / R^2) := by
  apply le_of_tendsto ((incoming_sum w i).norm.pow 2)
  refine Eventually.of_forall fun S => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  let P (q : Lattice) := length (i-q) ≤ R
  rw [← sum_filter_add_sum_filter_not S P]
  have lo := short_outputs w i rp (S.filter P) fun _ h => (mem_filter.mp h).2
  have hi := long_outputs w i rp (S.filter fun q => ¬ P q) fun _ h =>
    le_of_not_ge (mem_filter.mp h).2
  linarith only [lo,hi,sq_nonneg ((∑ q ∈ S with P q, ‖incoming w i q‖) -
    ∑ q ∈ S with ¬ P q, ‖incoming w i q‖)]

/-- Sum over the outputs before optimizing the input cutoff. Each
ordered pair occurs once when the whole output lattice is exhausted. -/
private theorem output_cutoff (w : State) (F : Finset Lattice) (c : Lattice → ℝ)
    {B R : ℝ} (bn : 0 ≤ B) (nn : ∀ i ∈ F, 0 ≤ c i) (cap : ∀ i ∈ F, c i ≤ B)
    (rp : 0 < R) :
    (∑ i ∈ F, c i * ‖bilinear w.val w.val i‖^2) ≤
      B*(52*R) * slopeSize w ^ 2 + (∑ i ∈ F, c i) * (2*(slopeSize w ^ 2 / R^2)) := by
  have total := (slopePair_sum w).prod_fiberwise (g := fun i => ∑' q, slopePair w i q)
    fun i => ((slopePair_sum w).summable.prod_factor i).hasSum
  have pos (i) : 0 ≤ ∑' q, slopePair w i q := tsum_nonneg (slopePair_nn w i)
  have all := (total.summable.sum_le_tsum F fun i _ => pos i).trans_eq total.tsum_eq
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left all (by positivity)) le_rfl)
  rw [mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi =>
    (mul_le_mul_of_nonneg_left (output_row w i rp) (nn i hi)).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cap i hi) (by positivity)) (pos i)) le_rfl

/-- The cube of the weighted output cost uses the total weight once
and its ceiling twice. The estimate also covers empty and zero lists. -/
theorem company_outputs (w : State) (F : Finset Lattice) (c : Lattice → ℝ)
    {B : ℝ} (bn : 0 ≤ B) (nn : ∀ i ∈ F, 0 ≤ c i) (cap : ∀ i ∈ F, c i ≤ B) :
    (∑ i ∈ F, c i * ‖bilinear w.val w.val i‖^2)^3 ≤
      54^3 * B^2 * (∑ i ∈ F, c i) * slopeSize w^6 := by
  by_cases zero : ∀ i ∈ F, c i = 0
  · rw [sum_eq_zero fun i hi => by rw [zero i hi,zero_mul],sum_eq_zero zero]
    simp
  push Not at zero
  obtain ⟨i,hi,nz⟩ := zero
  have cp := lt_of_le_of_ne (nn i hi) (Ne.symm nz)
  have bp := cp.trans_le (cap i hi)
  have pos := div_pos (cp.trans_le (single_le_sum nn hi)) bp
  let R := ((∑ j ∈ F, c j)/B)^(((3:ℕ):ℝ)⁻¹)
  have rp : 0 < R := Real.rpow_pos_of_pos pos _
  have root : R^3 = (∑ j ∈ F, c j)/B := Real.rpow_inv_natCast_pow pos.le (by decide)
  have mass : R^3*B = ∑ j ∈ F, c j := by rw [root,div_mul_cancel₀ _ bp.ne']
  have cost : (∑ j ∈ F, c j * ‖bilinear w.val w.val j‖^2) ≤ 54*B*R*slopeSize w^2 := by
    refine (output_cutoff w F c bn nn cap rp).trans_eq ?_
    rw [← mass]
    field_simp
    ring
  refine (pow_le_pow_left₀ (sum_nonneg fun j hj => mul_nonneg (nn j hj) (sq_nonneg _))
    cost 3).trans_eq ?_
  rw [← mass]
  ring

/-- At a pair of observation dates take P and G to be the trimmed
receipt and giving rates on their common active set. A lower bound
Z/D for the row energies converts the weighted output count into a
bound using only the total giving V and the slope at receipt. -/
theorem company_pointwise (w : State) (F : Finset Lattice) (P G v : Lattice → ℝ)
    {B Z D V : ℝ} (bn : 0 ≤ B) (zp : 0 < Z) (dn : 0 ≤ D)
    (vp : ∀ i ∈ F, 0 < v i) (gn : ∀ i ∈ F, 0 ≤ G i)
    (cap : ∀ i ∈ F, G i ≤ B*v i)
    (cost : ∀ i ∈ F, (P i)^2 ≤ 4*v i*‖bilinear w.val w.val i‖^2)
    (floor' : ∀ i ∈ F, Z ≤ D*v i) (small : (∑ i ∈ F, G i) ≤ V) :
    Z * (∑ i ∈ F, P i * G i / v i)^6 ≤ 216^3 * B^2 * D * V^4 * slopeSize w^6 := by
  let c (i : Lattice) := G i/v i
  have nn (i) (hi : i ∈ F) : 0 ≤ c i := div_nonneg (gn i hi) (vp i hi).le
  have vn := (sum_nonneg gn).trans small
  have mass : Z * (∑ i ∈ F, c i) ≤ D*V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left small dn)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => (mul_le_mul_of_nonneg_right (floor' i hi) (nn i hi)).trans_eq ?_
    rw [mul_assoc,mul_div_cancel₀ _ (vp i hi).ne']
  let M := ∑ i ∈ F, c i * ‖bilinear w.val w.val i‖^2
  have mn : 0 ≤ M := sum_nonneg fun i hi => mul_nonneg (nn i hi) (sq_nonneg _)
  have cs : (∑ i ∈ F, P i * G i / v i)^2 ≤ V * (4*M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ 4*M))
    unfold M
    rw [mul_sum]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul F gn
      (fun i hi => mul_nonneg (by norm_num) (mul_nonneg (nn i hi) (sq_nonneg _))) ?_
    intro i hi
    rw [mul_div_assoc,mul_pow]
    refine (mul_le_mul_of_nonneg_right (cost i hi) (sq_nonneg _)).trans_eq ?_
    unfold c
    have pos := vp i hi
    field_simp
  have bill := company_outputs w F c bn nn fun i hi => (div_le_iff₀ (vp i hi)).mpr (cap i hi)
  calc
    _ = Z * ((∑ i ∈ F, P i * G i / v i)^2)^3 := by rw [← pow_mul]
    _ ≤ Z * (V * (4*M))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) cs 3) zp.le
    _ = Z*(4*V)^3 * M^3 := by ring
    _ ≤ Z*(4*V)^3 * (54^3 * B^2 * (∑ i ∈ F, c i) * slopeSize w^6) :=
      mul_le_mul_of_nonneg_left bill (by positivity)
    _ = (216^3 * B^2 * V^3 * slopeSize w^6) * (Z * ∑ i ∈ F, c i) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left mass
      (by positivity : 0 ≤ 216^3 * B^2 * V^3 * slopeSize w^6)).trans_eq (by ring)

end
end APulso.CutFlow
