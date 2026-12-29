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

private theorem size_gap (p q : Lattice) :
    inner ℂ (freq p - freq q) (freq (p+q)) = (length p : ℂ)^2 - (length q : ℂ)^2 := by
  have add : freq (p+q) = freq p + freq q := by
    ext i
    fin_cases i <;> simp [freq]
  have size (r : Lattice) : ‖freq r‖ = length r := by
    simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]
  have same : inner ℂ (freq p) (freq q) = inner ℂ (freq q) (freq p) := by
    simp [freq, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [add, inner_sub_left, inner_add_right, inner_add_right, same,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, size, size]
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

end
end APulso.FourierProducts
