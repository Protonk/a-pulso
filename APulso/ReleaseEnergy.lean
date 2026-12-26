import APulso.ExactDates

/-! The price of a release controls its energy when the permitted
frequencies are bounded. The bound is uniform over all fitted data. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.Lifetime Toromi.SuccessorProcedure
noncomputable section

theorem SlowMode.energy_of_frequency_bound (v : State) {D : ℝ} (nn : 0 ≤ D)
    (support : ∀ k, v.val k ≠ 0 → length k ^ 2 ≤ D) :
    energy v ≤ D * minusOne v.val ^ 2 := by
  have sm := summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)
  have le : wiener v.val ≤ Real.sqrt D * minusOne v.val := by
    rw [wiener,minusOne,← tsum_mul_left]
    apply sm.2.1.tsum_le_tsum _ (sm.1.mul_left _)
    intro k
    by_cases h : v.val k = 0
    · simp [h,negativeRow]
    have nz : k ≠ 0 := fun e => h (e.symm ▸ v.property.1.1)
    have pos : 0 < length k := lt_of_lt_of_le zero_lt_one (frequency_gap nz)
    rw [negativeRow,← mul_assoc,← div_eq_mul_inv]
    exact le_mul_of_one_le_left (norm_nonneg _)
      ((one_le_div pos).mpr (Real.le_sqrt_of_sq_le (support k h)))
  have nonneg : 0 ≤ wiener v.val := tsum_nonneg fun _ => norm_nonneg _
  refine (SlowMode.energy_density v).trans ((pow_le_pow_left₀ nonneg le 2).trans_eq ?_)
  rw [mul_pow,Real.sq_sqrt nn]

namespace Slice.Late

private theorem release_support {n : ℕ} (r : ℝ) (b : Fin n → ℝ) (k : Lattice)
    (nz : (release r b).val k ≠ 0) :
    length k ^ 2 ≤ 1 + (2 * (n:ℝ) + 1)^2 := by
  obtain ⟨i,j,l⟩ := k
  have plane : l = 0 := by
    by_contra h
    exact nz (by simp [release,under,Band.pair,addKick,Band.shear,Band.cargo,Band.line,h])
  subst l
  have x : |i| ≤ 1 := by
    by_contra h
    rw [← Int.natCast_natAbs] at h
    exact nz (by simp [release,under,Band.pair,addKick,Band.shear,Band.cargo,Band.line,
      show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ -1 by omega])
  have y : |j| ≤ 2 * (n:ℤ) + 1 := by
    by_contra h
    rw [← Int.natCast_natAbs] at h
    have shear : tones 1 1 j = 0 := if_neg (by omega)
    have off (p : Fin n) : row 1 p j = 0 := by
      have ne : ¬(oddFreq p ≤ j.natAbs ∧ j.natAbs ≤ oddFreq p) := by
        unfold oddFreq
        omega
      simp [row,grad,tones,ne]
    apply nz
    simp [release,under,Band.pair,addKick,Band.shear,Band.cargo,Band.line,off,grad,shear]
    split_ifs <;> ext q <;> simp [PiLp.single_apply]
  have ix : |(i:ℝ)| ≤ 1 := by exact_mod_cast x
  have jy : |(j:ℝ)| ≤ 2 * (n:ℝ) + 1 := by exact_mod_cast y
  rw [Band.line_sq]
  exact add_le_add (by simpa using pow_le_pow_left₀ (abs_nonneg _) ix 2)
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) jy 2)

theorem release_energy {n : ℕ} {r B : ℝ} {b : Fin n → ℝ}
    (price : 3 * minusOne (release r b).val < B) :
    energy (release r b) ≤ (1 + (2 * (n:ℝ) + 1)^2) * B^2 := by
  have nn := minusOne_nonneg (release r b).val
  have le : minusOne (release r b).val ≤ B := by linarith only [nn,price]
  exact (SlowMode.energy_of_frequency_bound _ (by positivity) (release_support r b)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn le 2) (by positivity))

end Slice.Late
end
end APulso
