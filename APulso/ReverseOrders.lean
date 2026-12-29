import APulso.FourierProducts

/-! The two orders always have identical product decay. Their unprojected
sum has an additional linear constraint from the two transverse inputs. -/

namespace APulso.FourierProducts
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open APulso.Brocot
open scoped InnerProductSpace
noncomputable section

/-- Add the two orders before projecting off the direction p + q. -/
def both (u : State) (p q : Lattice) :=
  factor q (u.val p) • u.val q + factor p (u.val q) • u.val p

def combined (u : State) (p q : Lattice) :=
  incoming u (p + q) q + incoming u (p + q) p

theorem combined_eq (u : State) (p q : Lattice) :
    combined u p q = projection (p+q) (both u p q) := by
  simp only [combined, incoming, advectTerm, add_sub_cancel_right, add_sub_cancel_left,
    both, factor, smul_apply, innerSL_apply_apply, smul_eq_mul]
  simp only [projection, inner_add_right, add_div, add_smul]
  abel

theorem both_dot (u : State) (p q : Lattice) :
    inner ℂ (freq p) (both u p q) =
      -Complex.I * inner ℂ (freq q) (u.val p) * inner ℂ (freq p) (u.val q) ∧
    inner ℂ (freq p - freq q) (both u p q) = 0 := by
  simp only [both, inner_sub_left, inner_add_right, inner_smul_right,
    u.property.1.2.2, factor, smul_apply, innerSL_apply_apply, smul_eq_mul]
  constructor <;> ring

private theorem freq_sum (p q : Lattice) : freq (p+q) = freq p + freq q := by
  ext i
  fin_cases i <;> simp [freq]

private theorem freq_length (r : Lattice) : ‖freq r‖ = length r := by
  simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]

private theorem size_gap (p q : Lattice) :
    inner ℂ (freq p - freq q) (freq (p+q)) = (length p : ℂ)^2 - (length q : ℂ)^2 := by
  have same : inner ℂ (freq p) (freq q) = inner ℂ (freq q) (freq p) := by
    simp [freq, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [freq_sum, inner_sub_left, inner_add_right, inner_add_right, same,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, freq_length, freq_length]
  change (length p : ℂ)^2 + _ - (_ + (length q : ℂ)^2) = _
  ring

/-- The output projection can be undone on the sum of the two orders
whenever the two input lengths differ. -/
theorem recover_both (u : State) (p q : Lattice) (hne : length p ^ 2 ≠ length q ^ 2) :
    both u p q = combined u p q -
      (inner ℂ (freq p - freq q) (combined u p q) /
        ((length p : ℂ)^2 - (length q : ℂ)^2)) • freq (p+q) := by
  have gap : (length p : ℂ)^2 - (length q : ℂ)^2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hne)
  rw [combined_eq, projection, inner_sub_right, (both_dot u p q).2, zero_sub,
    inner_smul_right, size_gap, neg_div, mul_div_cancel_right₀ _ gap, neg_smul]
  abel

/-- At unequal lengths, cancellation of the two orders requires at least
one transporting factor to vanish. -/
theorem combined_ne_zero (u : State) (p q : Lattice) (hne : length p ^ 2 ≠ length q ^ 2)
    (hp : inner ℂ (freq q) (u.val p) ≠ 0) (hq : inner ℂ (freq p) (u.val q) ≠ 0) :
    combined u p q ≠ 0 := by
  intro h
  have eq := (both_dot u p q).1
  rw [recover_both u p q hne, h] at eq
  simp only [inner_zero_right, zero_div, zero_smul, sub_self] at eq
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hp) hq) eq.symm

/-- Contract the projected sum with one input frequency. The exact
loss involves the difference of the two squared lengths. -/
theorem projected_dot (u : State) (p q : Lattice) (hk : p+q ≠ 0) :
    (length (p+q) : ℂ)^2 * inner ℂ (freq p) (combined u p q) =
      ((length q : ℂ)^2 - (length p : ℂ)^2) * inner ℂ (freq p) (both u p q) := by
  have hn : (length (p+q) : ℂ)^2 ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans_le (frequency_gap hk)).ne')
  have sum : inner ℂ (freq (p+q)) (both u p q) = 2 * inner ℂ (freq p) (both u p q) := by
    have diff := (both_dot u p q).2
    rw [inner_sub_left] at diff
    rw [freq_sum, inner_add_left, ← sub_eq_zero.mp diff, two_mul]
  have dbl : 2 * inner ℂ (freq p) (freq (p+q)) =
      (length (p+q) : ℂ)^2 + ((length p : ℂ)^2 - (length q : ℂ)^2) := by
    have self : inner ℂ (freq (p+q)) (freq (p+q)) = (length (p+q) : ℂ)^2 := by
      rw [inner_self_eq_norm_sq_to_K, freq_length]
      rfl
    have pair := congrArg (fun v => inner ℂ v (freq (p+q))) (freq_sum p q)
    change inner ℂ (freq (p+q)) (freq (p+q)) = inner ℂ _ _ at pair
    rw [inner_add_left] at pair
    rw [← size_gap, inner_sub_left, ← self, pair]
    ring
  rw [combined_eq, projection, inner_sub_right, inner_smul_right, sum, mul_sub,
    ← mul_assoc, mul_div_cancel₀ _ hn]
  linear_combination -inner ℂ (freq p) (both u p q) * dbl

private theorem from_one_side (u : State) (p q : Lattice) (hk : p+q ≠ 0) :
    |length p - length q| * (‖inner ℂ (freq q) (u.val p)‖ * ‖inner ℂ (freq p) (u.val q)‖) ≤
      (length p + length q) * length p * ‖combined u p q‖ := by
  have hp : 0 ≤ length p := by rw [← freq_length]; exact norm_nonneg _
  have hq : 0 ≤ length q := by rw [← freq_length]; exact norm_nonneg _
  have hk' := (zero_lt_one.trans_le (frequency_gap hk))
  have tri : length (p+q) ≤ length p + length q := by
    simp only [← freq_length, freq_sum]
    exact norm_add_le _ _
  have eq := congrArg norm (projected_dot u p q hk)
  have absDiff : ‖(length q : ℂ)^2 - (length p : ℂ)^2‖ =
      |length p - length q| * (length p + length q) := by
    rw [← norm_neg, neg_sub, sq_sub_sq, norm_mul, ← Complex.ofReal_sub,
      ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg hp hq), mul_comm]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk',
    norm_mul, absDiff, (both_dot u p q).1, norm_mul, norm_mul, norm_neg,
    Complex.norm_I, one_mul] at eq
  have cs := norm_inner_le_norm (𝕜 := ℂ) (freq p) (combined u p q)
  rw [freq_length] at cs
  apply le_of_mul_le_mul_left _ (hk'.trans_le tri)
  calc
    _ = |length p - length q| * (length p + length q) *
        (‖inner ℂ (freq q) (u.val p)‖ * ‖inner ℂ (freq p) (u.val q)‖) := by ring
    _ = _ := eq.symm
    _ ≤ (length p + length q)^2 * (length p * ‖combined u p q‖) := by gcongr
    _ = _ := by ring

/-- Bound the product of the two transporting factors by the projected
sum. Use the shorter input for the contraction. -/
theorem factors_bound (u : State) (p q : Lattice) (hk : p+q ≠ 0) :
    |length p - length q| * (‖inner ℂ (freq q) (u.val p)‖ * ‖inner ℂ (freq p) (u.val q)‖) ≤
      2 * length p * length q * ‖combined u p q‖ := by
  have hp : 0 ≤ length p := by rw [← freq_length]; exact norm_nonneg _
  have hq : 0 ≤ length q := by rw [← freq_length]; exact norm_nonneg _
  rcases le_total (length p) (length q) with h|h
  · refine (from_one_side u p q hk).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith only [mul_le_mul_of_nonneg_left h hp]
  · have eq : combined u q p = combined u p q := by unfold combined; rw [add_comm q p, add_comm]
    have rev := from_one_side u q p (by rwa [add_comm])
    rw [abs_sub_comm, mul_comm ‖_‖, eq] at rev
    refine rev.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith only [mul_le_mul_of_nonneg_left h hq]

/-- Outside the narrow strips controlled by the lattice determinant,
a large product requires a projected contribution from this pair. -/
theorem product_bound (u : State) (p q : Lattice) (hp : p ≠ 0) (hq : q ≠ 0) (hk : p+q ≠ 0)
    (α : ‖u.val p‖ / (8 * length p * length q) ≤ ‖inner ℂ (freq q) (u.val p)‖)
    (β : ‖u.val q‖ / (8 * length q * length p) ≤ ‖inner ℂ (freq p) (u.val q)‖) :
    |length p - length q| * (‖u.val p‖ * ‖u.val q‖) ≤
      128 * length p ^ 3 * length q ^ 3 * ‖combined u p q‖ := by
  have pp := zero_lt_one.trans_le (frequency_gap hp)
  have pq := zero_lt_one.trans_le (frequency_gap hq)
  have a := (div_le_iff₀ (by positivity : 0 < 8 * length p * length q)).mp α
  have b := (div_le_iff₀ (by positivity : 0 < 8 * length q * length p)).mp β
  have bound := mul_le_mul_of_nonneg_left (mul_le_mul a b (norm_nonneg _) (by positivity))
    (abs_nonneg (length p - length q))
  refine bound.trans ?_
  convert mul_le_mul_of_nonneg_left (factors_bound u p q hk)
    (sq_nonneg (8 * length p * length q)) using 1 <;> ring

end
end APulso.FourierProducts
