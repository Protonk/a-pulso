import Mathlib.Analysis.PSeries

/-! Continuous nonnegative rows with uniformly small tails. Each separate
maximum occurs at a different point and the maxima have divergent sum. -/

namespace APulso.RowSupremum.Example
open Finset
noncomputable section

private def rise (x : unitInterval) (j : ℕ) := min ((2:ℝ)^j * x) 1

def row (x : unitInterval) (j : ℕ) := (rise x (j+1) - rise x j) / (j+1 : ℝ)

theorem continuous (j : ℕ) : Continuous (fun x => row x j) := by
  unfold row rise
  fun_prop

private theorem step (x : unitInterval) (j : ℕ) : rise x j ≤ rise x (j+1) :=
  min_le_min (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
    (Nat.le_succ j)) x.property.1) le_rfl

theorem nonneg (x : unitInterval) (j : ℕ) : 0 ≤ row x j :=
  div_nonneg (sub_nonneg.mpr (step x j)) (by positivity)

/-- Replace all denominators in the tail by the first one. The numerators
telescope and the resulting bound is independent of x. -/
theorem tail (x : unitInterval) (N : ℕ) :
    Summable (fun j => row x (N+j)) ∧ (∑' j, row x (N+j)) ≤ 1/(N+1 : ℝ) := by
  have cap (m : ℕ) : (∑ j ∈ range m, row x (N+j)) ≤ 1/(N+1 : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range m, (rise x (N+(j+1)) - rise x (N+j)) * (N+1 : ℝ)⁻¹ := by
        refine sum_le_sum fun j _ => ?_
        rw [← div_eq_mul_inv, ← Nat.add_assoc]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (step x (N+j))) (by positivity)
          (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right N j)) 1)
      _ = (rise x (N+m) - rise x N) / (N+1 : ℝ) := by
        rw [← sum_mul, sum_range_sub (fun j => rise x (N+j)), Nat.add_zero, div_eq_mul_inv]
      _ ≤ _ := by
        have lo : 0 ≤ rise x N := le_min (mul_nonneg (by positivity) x.property.1) zero_le_one
        exact (div_le_div_iff_of_pos_right (by positivity : 0 < (N+1 : ℝ))).mpr
          ((sub_le_self _ lo).trans (min_le_right _ _))
  exact ⟨summable_of_sum_range_le (fun _ => nonneg x _) cap,
    Real.tsum_le_of_sum_range_le (fun _ => nonneg x _) cap⟩

theorem sup_sum_le : (⨆ x, ∑' j, row x j) ≤ 1 :=
  ciSup_le fun x => by simpa using (tail x 0).2

def peak (j : ℕ) : unitInterval :=
  ⟨((2:ℝ)^(j+1))⁻¹, by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩

theorem at_peak (j : ℕ) : row (peak j) j = (1/2)/(j+1 : ℝ) := by
  have half : (2:ℝ)^j * ((2:ℝ)^(j+1))⁻¹ = 1/2 := by rw [pow_succ]; field_simp
  simp only [row, rise, peak, half, mul_inv_cancel₀ (by positivity : (2:ℝ)^(j+1) ≠ 0)]
  norm_num

theorem row_sup (j : ℕ) : (⨆ x, row x j) = (1/2)/(j+1 : ℝ) := by
  have cap (x) : row x j ≤ (1/2)/(j+1 : ℝ) := by
    unfold row rise
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    rw [sub_le_iff_le_add, add_min, pow_succ']
    have left := min_le_left (2 * 2^j * (x:ℝ)) 1
    have right := min_le_right (2 * 2^j * (x:ℝ)) 1
    exact le_min (by linarith) (by linarith)
  exact le_antisymm (ciSup_le cap)
    (le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr cap⟩ (peak j) (at_peak j).ge)

theorem not_summable_sup : ¬ Summable (fun j => ⨆ x, row x j) := by
  intro h
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  simpa [row_sup, ← mul_div_assoc] using h.mul_left 2

end
end APulso.RowSupremum.Example
