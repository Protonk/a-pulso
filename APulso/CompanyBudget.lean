import APulso.CompanyExterior
import APulso.CompanyShare

/-! The same omission budget pays for both sides of a prior cover.
Only the square root term grows with the number of extra deletions. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

variable {u g : ℝ → State} {s T r a t b L δ M A l : ℝ} {k m : ℕ}
  {C E : Lattice → ℝ} {z : ℝ × ℝ} {S F : Finset Lattice}

theorem historyCost_le_div (allow : Allowance C) (factor : 1 ≤ A) (hl : l ∈ Ioc (0:ℝ) 1)
    (budget : l^2 * m ≤ (k:ℝ)) (v : State) (i : Lattice) :
    historyCost C A m v i ≤ historyCost C A k v i / l := by
  have lp := hl.1
  have nn := Brocot.inputSquares_nn v i
  have root : l * Real.sqrt (m * Brocot.inputSquares v i) ≤
      Real.sqrt (k * Brocot.inputSquares v i) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right budget nn
  have hn : 0 ≤ length i := norm_nonneg _
  have an := zero_le_one.trans factor
  have mc := mixCost_nn allow v i
  have self := selfMixCost_nn v i
  have ci := allow.nn i
  rw [le_div_iff₀' lp,historyCost,historyCost,inputCost,inputCost,mul_add,mul_add]
  refine add_le_add (add_le_add (mul_le_of_le_one_left (by positivity) hl.2) ?_)
    (mul_le_of_le_one_left (by positivity) hl.2)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left root (by positivity)

/-- The signed work on the original cut and on the retained exterior
have the same strict sign whenever the charge fits the oriented work. -/
theorem exterior_direction (allow : Allowance C) (factor : 1 ≤ A) {d : ℝ} (unit : |d| = 1)
    (hl : l ∈ Ioc (0:ℝ) 1) (budget : l^2 * m ≤ (k:ℝ)) (v : State) (ne : F.Nonempty)
    (guard : ∀ i ∈ F, historyCost C A k v i < l * (d * LineWork.work v i))
    (W : Lattice → Finset Lattice) (size : ∀ i ∈ F, (W i).card ≤ m) :
    0 < d * exteriorReceipt C A F W v := by
  have err := exteriorReceipt_error allow factor v W size
  have lt : (∑ i ∈ F, historyCost C A m v i) < d * ∑ i ∈ F, LineWork.work v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty ne fun i hi =>
      (historyCost_le_div allow factor hl budget v i).trans_lt ((div_lt_iff₀' hl.1).mpr (guard i hi))
  have h := le_abs_self (d * ((∑ i ∈ F, LineWork.work v i) - exteriorReceipt C A F W v))
  rw [abs_mul,unit,one_mul,mul_sub] at h
  linarith only [h,err,lt]

/-- The enlarged list is paid for on the entire earlier interval as
well as at each later date. The list does not enter the choice of dates. -/
theorem CompanyReading.erasure_cover (read : CompanyReading u g r a t b L δ M E
    (fun i q => historyCost C A k (u q) i) l z S)
    (run : Run u g s T) (sa : s ≤ a) (bt : b < T) (allow : Allowance C) (factor : 1 ≤ A)
    (hl : l ∈ Ioc (0:ℝ) 1) (budget : l^2 * m ≤ (k:ℝ)) :
    let Y := fun i q => historyCost C A m (u q) i
    ∃ i j i' j', z.1 ∈ Ioo i j ∧ z.2 ∈ Ioo i' j' ∧
      Ioo i j ⊆ Ioo a t ∧ Ioo i' j' ⊆ Ioo t b ∧
      ∀ x ∈ Ioo i j, ∀ c y, c < y → Icc c y ⊆ Ioo i' j' →
      ∀ F ⊆ S, F.Nonempty →
        (∀ p ∈ F, historyCost C A k (u x) p < l * (1 * LineWork.work (u x) p)) ∧
        (∀ q ∈ Icc c y, ∀ p ∈ F, historyCost C A k (u q) p < l * (-1 * LineWork.work (u q) p)) ∧
        PriorCover (coverReceipt u g Y F) (coverDemand u Y F) x c y
        (99/200 * ∑ p ∈ F, ‖(u y).val p‖^2) :=
  read.prior_cover_with run sa bt (historyCost_error run allow factor k) hl.1
    (historyCost_error run allow factor m) fun i q => historyCost_le_div allow factor hl budget (u q) i

/-- At the hundred-row settings the sign survives deletion of all
crossing orders mentioning any of 53 million classes through either
input. Each output can choose its own classes. -/
theorem crossingInputs_direction (allow : Allowance C) (factor : 1 ≤ A) {d : ℝ}
    (unit : |d| = 1) (v : State) (ne : F.Nonempty)
    (guard : ∀ i ∈ F, historyCost C A 21200 v i < 1/100 * (d * LineWork.work v i))
    (H : Lattice → Finset Lattice)
    (names : ∀ i ∈ F, ((H i).image fun p => ({p,-p} : Finset Lattice)).card ≤ 53000000) :
    0 < d * exteriorReceipt C A F (fun i => crossingInputs F (H i) i) v := by
  refine exterior_direction (m := 212000000) allow factor unit (by norm_num) (by norm_num)
    v ne guard _ ?_
  intro i hi
  exact (crossingInputs_card F (H i) i).trans (by have := names i hi; omega)

end
end APulso.CutFlow
