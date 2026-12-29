import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Subtract the homogeneous iterate at the same stage before taking
the maximum. The index type can include the date. -/

namespace APulso.RelayStop
open Finset
noncomputable section

variable {ι : Type*} (N : ι → ℕ) (h z : ℕ → ι → ℝ)

def excess (i : ι) : ℝ :=
  (range (N i + 1)).sup' nonempty_range_add_one
    (fun n => max 0 (h n i - z n i))

def endValue (v : ℕ → ι → ℝ) (i : ι) : ℝ := v (N i) i

theorem within (i : ι) (n : ℕ) (ok : n ≤ N i) :
    h n i ≤ excess N h z i + z n i := by
  have m : n ∈ range (N i + 1) := mem_range.mpr (by omega)
  exact sub_le_iff_le_add.mp ((le_max_right _ _).trans
    (le_sup' (fun j => max 0 (h j i - z j i)) m))

theorem last (i : ι) :
    endValue N h i ≤ excess N h z i + endValue N z i :=
  within N h z i (N i) le_rfl

theorem excess_bounds (x : ι → ℝ)
    (low : ∀ n i, 0 ≤ z n i) (hi : ∀ n i, h n i ≤ x i)
    (pos : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ excess N h z i ∧ excess N h z i ≤ x i := by
  constructor
  · have m : 0 ∈ range (N i + 1) := mem_range.mpr (by omega)
    exact (le_max_left _ _).trans (le_sup' (fun n => max 0 (h n i - z n i)) m)
  · exact sup'_le _ _ fun n _ =>
      max_le (pos i) ((sub_le_self _ (low n i)).trans (hi n i))

theorem all_stages (low : ∀ n i, 0 ≤ z n i)
    (stop : ∀ i n, N i ≤ n → h n i = endValue N h i) (n : ℕ) (i : ι) :
    h n i ≤ (excess N h z i + endValue N z i) + z n i := by
  rcases le_total n (N i) with early | late
  · exact (within N h z i n early).trans
      (add_le_add_left (le_add_of_nonneg_right (low (N i) i)) _)
  rw [stop i n late]
  exact (last N h z i).trans (le_add_of_nonneg_right (low n i))

/-- Require positive comparison only on the arrays used in the proof.
For the heat operator pass is monotonicity and K(z n) = z (n+1). -/
theorem cancel (b : ι → ℝ) (K : (ι → ℝ) → ι → ℝ)
    (low : ∀ n i, 0 ≤ z n i) (start : ∀ i, h 0 i = z 0 i)
    (stop : ∀ i n, N i ≤ n → h n i = endValue N h i)
    (step : ∀ i n, n < N i → h (n+1) i ≤ b i + K (h n) i)
    (pos : ∀ i, 0 ≤ b i + K (excess N h z + endValue N z) i)
    (pass : ∀ n, (∀ i, h n i ≤ (excess N h z i + endValue N z i) + z n i) →
      ∀ i, K (h n) i ≤ K (excess N h z + endValue N z) i + z (n+1) i)
    (i : ι) : excess N h z i ≤ b i + K (excess N h z + endValue N z) i := by
  refine sup'_le _ _ fun n hn => max_le (pos i) ?_
  cases n with
  | zero => rw [start, sub_self]; exact pos i
  | succ n =>
    have stage : n < N i := Nat.lt_of_succ_lt_succ (mem_range.mp hn)
    have bound := pass n (all_stages N h z low stop n) i
    linarith only [step i n stage, bound]

end
end APulso.RelayStop
