import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace APulso.RowSupremum
open Set

variable {α ι : Type*}

/-- Both orders of summation and supremum, with convergence and boundedness
for each of the four operations. The rows may attain their maxima at different dates. -/
structure Bounds (b : α → ι → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ x k, 0 ≤ b x k
  summable : ∀ x, Summable (b x)
  row_bdd : ∀ k, BddAbove (range fun x => b x k)
  summable_sup : Summable (fun k => ⨆ x, b x k)
  sum_bdd : BddAbove (range fun x => ∑' k, b x k)
  sup_sum_le : (⨆ x, ∑' k, b x k) ≤ ∑' k, ⨆ x, b x k
  sum_sup_le : (∑' k, ⨆ x, b x k) ≤ C

/-- Read each row at any one of its dates. -/
theorem Bounds.select {b : α → ι → ℝ} {C : ℝ} (h : Bounds b C) (date : ι → α) :
    Summable (fun k => b (date k) k) ∧ (∑' k, b (date k) k) ≤ C := by
  have cap (k) : b (date k) k ≤ ⨆ x, b x k := le_ciSup (h.row_bdd k) (date k)
  have sm := Summable.of_nonneg_of_le (fun k => h.nonneg (date k) k) cap h.summable_sup
  exact ⟨sm,(sm.tsum_le_tsum cap h.summable_sup).trans h.sum_sup_le⟩

/-- A single summable envelope for nonnegative rows bounds even the sum
of the separate suprema. No continuity or attainment is required. -/
theorem bound [Nonempty α] {b : α → ι → ℝ} {M : ι → ℝ}
    (hM : Summable M) (h0 : ∀ x k, 0 ≤ b x k) (hb : ∀ x k, b x k ≤ M k) :
    Bounds b (∑' k, M k) := by
  have summable (x) := Summable.of_nonneg_of_le (h0 x) (hb x) hM
  have row_bdd (k) : BddAbove (range fun x => b x k) :=
    ⟨M k, forall_mem_range.mpr fun x => hb x k⟩
  have upper (k) : (⨆ x, b x k) ≤ M k := ciSup_le fun x => hb x k
  obtain ⟨a⟩ := ‹Nonempty α›
  have sums : Summable (fun k => ⨆ x, b x k) :=
    Summable.of_nonneg_of_le (fun k => (h0 a k).trans (le_ciSup (row_bdd k) a)) upper hM
  have point (x) : (∑' k, b x k) ≤ ∑' k, ⨆ y, b y k :=
    (summable x).tsum_le_tsum (fun k => le_ciSup (row_bdd k) x) sums
  exact ⟨h0, summable, row_bdd, sums, ⟨_, forall_mem_range.mpr point⟩,
    ciSup_le point, sums.tsum_le_tsum upper hM⟩

end APulso.RowSupremum
