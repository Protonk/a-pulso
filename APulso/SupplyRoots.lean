import APulso.BrocotMixed
import APulso.SupplyBound

/-! Cost of testing the current nonlinear coefficient against the
velocity with one power of the output length. -/

namespace APulso.SupplyRoots
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot Finset
open scoped InnerProductSpace
noncomputable section

def production (u : State) (k : Lattice) : ℝ :=
  length k * SupplyBound.along (u.val k) (bilinear u.val u.val k)

theorem row (u : State) {k : Lattice} (hk : k ≠ 0) :
    production u k ^ 2 ≤
      (length k ^ 3 * ‖u.val k‖ ^ 2) * (4 * energy u * slopeSize u / length k) := by
  have h := (Complex.abs_re_le_norm (inner ℂ (u.val k) (bilinear u.val u.val k))).trans
    (norm_inner_le_norm ..)
  have s := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at s
  have step := s.trans (mul_le_mul_of_nonneg_left (full_bound u k) (sq_nonneg ‖u.val k‖))
  unfold production SupplyBound.along
  rw [mul_pow]
  have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap hk)
  refine (mul_le_mul_of_nonneg_left step (sq_nonneg (length k))).trans_eq ?_
  field_simp

/-- One may choose the tested rows separately at each date. -/
theorem bill (u : State) (R : Finset Lattice) (nz : ∀ k ∈ R, k ≠ 0) :
    (∑ k ∈ R, production u k) ^ 2 ≤ (∑ k ∈ R, length k ^ 3 * ‖u.val k‖ ^ 2) *
      (4 * energy u * slopeSize u * ∑ k ∈ R, (length k)⁻¹) := by
  rw [mul_sum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  · intro k _
    have h := (sq_nonneg _).trans (full_bound u k)
    exact mul_nonneg h (inv_nonneg.mpr (norm_nonneg _))
  · intro k hk
    simpa only [div_eq_mul_inv] using row u (nz k hk)

theorem excess {P Z B : ℝ} (hp : 0 ≤ Z) (hB : 0 ≤ B) (h : P ^ 2 ≤ Z * B) :
    max (P - Z / 2) 0 ≤ B / 2 := by
  apply max_le _ (by positivity)
  by_contra! gt
  have H : Z + B < 2 * P := by linarith
  have strict := pow_lt_pow_left₀ H (add_nonneg hp hB) (by decide : (2:ℕ) ≠ 0)
  nlinarith [sq_nonneg (Z - B)]

end
end APulso.SupplyRoots
