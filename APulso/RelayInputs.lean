import APulso.RelayReuse
import APulso.SupplyConvolution

/-! A large current contribution forces a lower bound on the half-derivative
mass of its actual input rows. A signed input counts once in the mass,
even when it contributes to many different outputs. -/

namespace APulso.RelayInputs
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot RelayRoots SupplyBound Finset
open scoped InnerProductSpace
noncomputable section

private theorem high (u : State) (R : Finset Lattice) :
    (∑ k ∈ R, length k ^ 3 * ‖u.val k‖ ^ 2) ≤ Z u :=
  ((Z_sum u).summable.sum_le_tsum R (fun _ _ =>
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))).trans_eq (Z_sum u).tsum_eq

/-- Test a scalar convolution majorant against the actual output rows.
The same bound applies to the full production and to a selection. -/
private theorem test (u : State) (R : Finset Lattice) {a f : Lattice → ℝ} {A : ℝ}
    (za : a 0 = 0) (ha : HasSum (fun q => (length q * a q) ^ 2) A)
    (row : ∀ k ∈ R, |f k| ≤ length k * ‖u.val k‖ * (length k * ∑' q, a q * a (k-q))) :
    (∑ k ∈ R, f k) ^ 2 ≤ 312 * Z u * A ^ 2 := by
  let D (k : Lattice) := length k * ∑' q, a q * a (k-q)
  have conv := SupplyConvolution.bound za za ha ha
  have nn (k) : 0 ≤ D k ^ 2 / length k := div_nonneg (sq_nonneg _) (norm_nonneg _)
  have sum : (∑ k ∈ R, D k ^ 2 / length k) ≤ 312 * (A * A) :=
    (conv.1.sum_le_tsum R (fun k _ => nn k)).trans conv.2
  have cs : (∑ k ∈ R, f k) ^ 2 ≤
      (∑ k ∈ R, length k ^ 3 * ‖u.val k‖ ^ 2) * ∑ k ∈ R, D k ^ 2 / length k := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun k _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
    · exact fun k _ => nn k
    intro k hk
    have le : |f k| ≤ length k * ‖u.val k‖ * D k := row k hk
    have b := pow_le_pow_left₀ (abs_nonneg _) le 2
    rw [sq_abs] at b
    refine b.trans_eq ?_
    by_cases z : length k = 0
    · simp [z]
    field_simp
  exact cs.trans ((mul_le_mul (high u R) sum (sum_nonneg fun k _ => nn k)
    (Z_nn u)).trans_eq (by ring))

/-- Section 1.33.15 for every finite set of outputs, with no sign
restriction on their nonlinear production. -/
theorem production_sq (u : State) (R : Finset Lattice) :
    (∑ k ∈ R, SupplyRoots.production u k) ^ 2 ≤ 312 * Z u * slopeSize u ^ 2 := by
  let a (q : Lattice) := ‖u.val q‖
  have za : a 0 = 0 := by simp [a, u.property.1.1]
  have ha : HasSum (fun q => (length q * a q) ^ 2) (slopeSize u) := by
    simpa only [profile, pow_one, a, slopeSize] using squares u 1 (by decide)
  apply test u R za ha
  intro k _
  have len : 0 ≤ length k := norm_nonneg _
  have coef : ‖bilinear u.val u.val k‖ ≤ length k * ∑' q, a q * a (k-q) := by
    have sm := (incoming_sum u k).summable.norm
    have maj := (SupplyConvolution.converges za za ha.summable ha.summable k).mul_left (length k)
    rw [← (incoming_sum u k).tsum_eq, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm sm).trans (sm.tsum_le_tsum (ReturnQuota.at_output u k) maj)
  rw [SupplyRoots.production, along, abs_mul, abs_of_nonneg len, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left coef (norm_nonneg _)))) len

/-- Interpolate only on the named inputs. They need not occur in
opposite pairs or be disjoint from the receiving rows. -/
theorem interpolate (u : State) (I : Finset Lattice) :
    (∑ k ∈ I, (length k * ‖u.val k‖) ^ 2) ^ 2 ≤
      (∑ k ∈ I, length k * ‖u.val k‖ ^ 2) * Z u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (high u I)
    (sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  · exact fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  · intro k _
    exact le_of_eq (by ring)

/-- For each k the transported keys form a finite set, so an ordered
split is charged at most once. Both endpoints lie in the same mask I. -/
theorem absolute_sq (u : State) (R : Finset Lattice) (S : Lattice → Finset Lattice)
    (I : Finset Lattice) (inside : ∀ k ∈ R, ∀ q ∈ S k, q ∈ I ∧ k-q ∈ I) :
    (∑ k ∈ R, ∑ q ∈ S k, length k * ‖u.val k‖ * ‖incoming u k q‖) ^ 2 ≤
      312 * (∑ k ∈ I, length k * ‖u.val k‖ ^ 2) * Z u ^ 2 := by
  let a (q : Lattice) := if q ∈ I then ‖u.val q‖ else 0
  have nn (q) : 0 ≤ a q := by unfold a; split <;> simp
  have za : a 0 = 0 := by simp [a, u.property.1.1]
  have ha : HasSum (fun q => (length q * a q) ^ 2)
      (∑ q ∈ I, (length q * ‖u.val q‖) ^ 2) := by
    have h : HasSum (fun q => (length q * a q) ^ 2) (∑ q ∈ I, (length q * a q) ^ 2) :=
      hasSum_sum_of_ne_finset_zero (s := I) (fun q hq => by simp [a, hq])
    rwa [sum_congr rfl (fun q hq => show (length q * a q) ^ 2 =
      (length q * ‖u.val q‖) ^ 2 by simp [a, hq])] at h
  have upper := mul_le_mul_of_nonneg_left (interpolate u I)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 312) (Z_nn u))
  refine le_trans ?_ (upper.trans_eq (by ring))
  apply test u R za ha
  intro k hk
  have len : 0 ≤ length k := norm_nonneg _
  have conv := SupplyConvolution.converges za za ha.summable ha.summable k
  rw [abs_of_nonneg (sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg len (norm_nonneg _)) (norm_nonneg _)), ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg len (norm_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (conv.sum_le_tsum (S k)
    (fun q _ => mul_nonneg (nn q) (nn (k-q)))) len)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq',hp'⟩ := inside k hk q hq
  simpa only [a, if_pos hq', if_pos hp'] using ReturnQuota.at_output u k q

/-- The conclusion also holds if every selected transfer is replaced
by its absolute length before summation. -/
theorem absolute_mass (u : State) (R : Finset Lattice) (S : Lattice → Finset Lattice)
    (I : Finset Lattice) (inside : ∀ k ∈ R, ∀ q ∈ S k, q ∈ I ∧ k-q ∈ I)
    {α : ℝ} (ha : 0 ≤ α)
    (big : α * Z u < ∑ k ∈ R, ∑ q ∈ S k, length k * ‖u.val k‖ * ‖incoming u k q‖) :
    α ^ 2 < 312 * (∑ k ∈ I, length k * ‖u.val k‖ ^ 2) := by
  have ub := absolute_sq u R S I inside
  have pos : 0 < Z u := by
    by_contra! bad
    have z := le_antisymm bad (Z_nn u)
    rw [z, mul_zero] at big
    rw [z, zero_pow (by decide : 2 ≠ 0), mul_zero] at ub
    exact (sq_pos_of_pos big).not_ge ub
  exact RelayReuse.input_mass pos ha big ub

/-- Section 1.33.19 with the actual signed contributions after projection.
No positivity of the individual orders is required. -/
theorem input_mass (u : State) (R : Finset Lattice) (S : Lattice → Finset Lattice)
    (I : Finset Lattice) (inside : ∀ k ∈ R, ∀ q ∈ S k, q ∈ I ∧ k-q ∈ I)
    {α : ℝ} (ha : 0 ≤ α)
    (big : α * Z u < ∑ k ∈ R, ∑ q ∈ S k, length k * along (u.val k) (incoming u k q)) :
    α ^ 2 < 312 * (∑ k ∈ I, length k * ‖u.val k‖ ^ 2) := by
  refine absolute_mass u R S I inside ha (big.trans_le ?_)
  refine sum_le_sum fun k _ => sum_le_sum fun q _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (norm_inner_le_norm ..)) (norm_nonneg _)

end
end APulso.RelayInputs
