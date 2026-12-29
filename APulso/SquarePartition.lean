import APulso.RelayReuse

/-! Split finite sums into dyadic bands with a closed lower endpoint
and an open upper endpoint. The cutoff may vary from sum to sum. -/

namespace APulso.SquarePartition
open Finset
open scoped Classical
noncomputable section

variable {α : Type*}

def band (f : α → ℝ) (T : Finset α) (P : ℝ) : Finset α :=
  T.filter fun e => P ≤ f e ∧ f e < 2*P

theorem split (f g : α → ℝ) (T : Finset α) {r : ℝ} (hr : 0 ≤ r) :
    (∑ e ∈ T with f e < r, g e) + (∑ e ∈ band f T r, g e) =
      ∑ e ∈ T with f e < 2*r, g e := by
  have disj : Disjoint (T.filter fun e => f e < r) (band f T r) :=
    disjoint_left.mpr fun _ he hf => (not_le.mpr (mem_filter.mp he).2) (mem_filter.mp hf).2.1
  rw [← sum_union disj]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_union, mem_filter, band]
  by_cases he : f e < r
  · simp [he, he.trans_le (show r ≤ 2*r by linarith), not_le.mpr he]
  simp [he, le_of_not_gt he]

theorem below (f g : α → ℝ) (T : Finset α) (n : ℕ) (low : ∀ e ∈ T, 1 ≤ f e) :
    (∑ e ∈ T with f e < (2:ℝ)^n, g e) =
      ∑ i ∈ range n, ∑ e ∈ band f T ((2:ℝ)^i), g e := by
  induction n with
  | zero =>
    have empty : (T.filter fun e => f e < 1) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,lt⟩ := mem_filter.mp he
      exact not_le.mpr lt (low e he)
    simp [empty]
  | succ n ih =>
    rw [pow_succ', ← split f g T (by positivity), sum_range_succ, ih]

theorem partition (f g : α → ℝ) (T : Finset α) {n : ℕ}
    (low : ∀ e ∈ T, 1 ≤ f e) (high : ∀ e ∈ T, f e < (2:ℝ)^n) :
    (∑ e ∈ T, g e) = ∑ i ∈ range n, ∑ e ∈ band f T ((2:ℝ)^i), g e := by
  rw [← below f g T n low, filter_true_of_mem high]

/-- The small bands cost at most two normalized widths together. -/
theorem small (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ range n, if (2:ℝ)^i < Real.sqrt r then (2:ℝ)^i / Real.sqrt r else 0) ≤ 2 := by
  have total (m : ℕ) : (∑ i ∈ range m, (2:ℝ)^i) = (2:ℝ)^m - 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : (2:ℝ)^n < Real.sqrt r
    · calc
        _ ≤ ∑ i ∈ range (n+1), (2:ℝ)^i / Real.sqrt r := by
          refine sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_rfl
          positivity
        _ ≤ 2 := by
          rw [← sum_div, total, div_le_iff₀ (by positivity : 0 < Real.sqrt r), pow_succ']
          linarith
    rw [sum_range_succ, if_neg h, add_zero]
    exact ih

end
end APulso.SquarePartition
