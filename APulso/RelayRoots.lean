import APulso.SupplyRoots

/-! A strict excess on a finite set of output rows survives every
deletion with a prescribed sum of reciprocal lengths. The threshold
uses the factor four in (51). -/

namespace APulso.RelayRoots
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset Filter SupplyRoots
open scoped InnerProductSpace
noncomputable section

def threshold (D X Z E Y : ℝ) := 2 * Real.sqrt (Z * E * Y * D * (1+X))

section Scalar
variable {α β D X Z E Y : ℝ}

/-- Pay for the deletion threshold with a fraction of the dissipation. -/
theorem threshold_le (gap : α < β) (hd : 0 ≤ D) (hx : 0 ≤ X)
    (hz : 0 ≤ Z) (he : 0 ≤ E) (hy : 0 ≤ Y) :
    threshold D X Z E Y ≤ (β-α) * Z + D * E * Y * (1+X) / (β-α) := by
  have pos := sub_pos.mpr gap
  let U := (β-α) * Z
  let V := D * E * Y * (1+X) / (β-α)
  have eq : Z * E * Y * D * (1+X) = U * V := by
    unfold U V
    field_simp
  have nu : 0 ≤ U := mul_nonneg pos.le hz
  have nv : 0 ≤ V := by unfold V; positivity
  rw [threshold, eq]
  change 2 * Real.sqrt (U * V) ≤ U + V
  apply le_of_sq_le_sq _ (add_nonneg nu nv)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg nu nv)]
  nlinarith only [sq_nonneg (U-V)]

theorem excess (F : ℝ) (gap : α < β) (hd : 0 ≤ D) (hx : 0 ≤ X)
    (hz : 0 ≤ Z) (he : 0 ≤ E) (hy : 0 ≤ Y) :
    max (F - β * Z) 0 ≤ max (F - α * Z - threshold D X Z E Y) 0 +
      D * E * Y * (1+X) / (β-α) := by
  have pos := sub_pos.mpr gap
  have l := threshold_le gap hd hx hz he hy
  apply max_le
  · linarith only [l, le_max_left (F - α * Z - threshold D X Z E Y) 0]
  · exact add_nonneg (le_max_right _ _) (by positivity)

/-- Upon division as in (50), the extra term has only the energy and
squared slope of the full state. -/
theorem excess_div (F : ℝ) (gap : α < β) (hd : 0 ≤ D) (hx : 0 ≤ X)
    (hz : 0 ≤ Z) (he : 0 ≤ E) (hy : 0 ≤ Y) :
    max (F - β * Z) 0 / (1+X) ≤ max (F - α * Z - threshold D X Z E Y) 0 / (1+X) +
      D * E * Y / (β-α) := by
  have pos := sub_pos.mpr gap
  refine (div_le_div_of_nonneg_right (excess F gap hd hx hz he hy)
    (by positivity : 0 ≤ 1+X)).trans_eq ?_
  rw [add_div]
  field_simp

end Scalar

def X (u : State) := ∑' k, length k * ‖u.val k‖ ^ 2
def Z (u : State) := ∑' k, length k ^ 3 * ‖u.val k‖ ^ 2
def loss (D : ℝ) (u : State) := threshold D (X u) (Z u) (energy u) (Brocot.slopeSize u)

theorem X_nn (u : State) : 0 ≤ X u :=
  tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)

theorem Z_nn (u : State) : 0 ≤ Z u :=
  tsum_nonneg fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)

theorem X_sum (u : State) : HasSum (fun k => length k * ‖u.val k‖ ^ 2) (X u) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (sq_nonneg _)) ?_
    (Brocot.squares u 1 (by decide)).summable
  intro k
  by_cases z : k = 0
  · simp [z, u.property.1.1, profile]
  rw [profile, pow_one, mul_pow, sq (length k)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (norm_nonneg _) (frequency_gap z)) (sq_nonneg _)

theorem Z_sum (u : State) : HasSum (fun k => length k ^ 3 * ‖u.val k‖ ^ 2) (Z u) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)) ?_
    (Brocot.squares u 2 (by decide)).summable
  intro k
  by_cases z : k = 0
  · simp [z, u.property.1.1, profile]
  rw [profile, mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (frequency_gap z) (by decide)) (sq_nonneg _)

variable {α β D : ℝ} {R S : Finset Lattice}

/-- Control even a signed sum on the removed rows. -/
theorem removed (u : State) (hd : 0 ≤ D) (nz : ∀ k ∈ S, k ≠ 0)
    (cost : (∑ k ∈ S, (length k)⁻¹) ≤ D * (1 + X u)) :
    |∑ k ∈ S, production u k| ≤ loss D u := by
  have x := X_nn u
  have z := Z_nn u
  have e := energy_nn u
  have y : 0 ≤ Brocot.slopeSize u := sq_nonneg _
  have top := ((Z_sum u).summable.sum_le_tsum S
    (fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))).trans_eq (Z_sum u).tsum_eq
  have mass : 0 ≤ ∑ k ∈ S, (length k)⁻¹ :=
    sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  unfold loss threshold
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  refine (bill u S nz).trans ?_
  exact (mul_le_mul top (mul_le_mul_of_nonneg_left cost
    (by positivity : 0 ≤ 4 * energy u * Brocot.slopeSize u)) (by positivity) z).trans_eq (by ring)

/-- The same set R works for every allowed subset S of signed output keys. -/
theorem retain (u : State) (hd : 0 ≤ D) (nz : ∀ k ∈ R, k ≠ 0)
    (big : α * Z u + loss D u < ∑ k ∈ R, production u k)
    (sub : S ⊆ R) (cost : (∑ k ∈ S, (length k)⁻¹) ≤ D * (1 + X u)) :
    α * Z u < ∑ k ∈ R \ S, production u k := by
  have small := (le_abs_self _).trans (removed u hd (fun k hk => nz k (sub hk)) cost)
  rw [← sum_sdiff sub] at big
  linarith only [small, big]


theorem production_sum (u : State) : Summable (production u) := by
  have first := (summable_masses u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).2.2
  apply Summable.of_norm_bounded (first.mul_right (Real.sqrt (4 * energy u * Brocot.slopeSize u)))
  intro k
  have coef := (Complex.abs_re_le_norm (inner ℂ (u.val k) (bilinear u.val u.val k))).trans
    (norm_inner_le_norm ..)
  have h := coef.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (Brocot.full_bound u k)) (norm_nonneg _))
  rw [production, SupplyBound.along, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ length k from norm_nonneg _), profile, pow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- An infinite set with a strict excess supplies one finite set that
works simultaneously for every allowed removal. -/
theorem witness (u : State) (hd : 0 ≤ D) (T : Set Lattice) (nz : ∀ k ∈ T, k ≠ 0)
    (big : α * Z u + loss D u < ∑' k, T.indicator (production u) k) :
    ∃ R : Finset Lattice, (∀ k ∈ R, k ∈ T) ∧
      α * Z u + loss D u < (∑ k ∈ R, production u k) ∧
      ∀ S ⊆ R, (∑ k ∈ S, (length k)⁻¹) ≤ D * (1 + X u) →
        α * Z u < ∑ k ∈ R \ S, production u k := by
  classical
  obtain ⟨F,hF⟩ := (((production_sum u).indicator T).hasSum.eventually_const_lt big).exists
  let R := F.filter (· ∈ T)
  have sub : ∀ k ∈ R, k ∈ T := fun _ hk => (mem_filter.mp hk).2
  have hR : α * Z u + loss D u < ∑ k ∈ R, production u k := by
    simpa only [R, sum_filter, Set.indicator] using hF
  exact ⟨R, sub, hR, fun _ => retain u hd (fun k hk => nz k (sub k hk)) hR⟩

end
end APulso.RelayRoots
