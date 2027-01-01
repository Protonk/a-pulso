import APulso.TradeHeat

/-! At a protected reading every company member clears its own
allowance. The cost of a failed output covers all ordered work
at that row in either direction. -/

namespace APulso.CutFlow.Trade
open Toromi.Sobolev Toromi.SuccessorProcedure Set

variable {C : Lattice → ℝ} {A l : ℝ} {v : State} {k : ℕ} {i : Lattice} {F : Finset Lattice}

theorem high_output_abs (allow : Allowance C) (ha : 1 ≤ A) (hl : l ≤ 1)
    (guard : historyCost C A k v i < l * |LineWork.work v i|) :
    Above C A v i := by
  by_contra low
  have bound : |LineWork.work v i| ≤ ∑' p, |edge v p i| := by
    rw [← (received v i).tsum_eq]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (received v i).summable.norm
  apply guard.not_ge
  exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans
    (bound.trans ((edge_abs_le_output low).trans (le_add_of_nonneg_left
      (inputCost_nn allow ha k v i))))

theorem high_output (allow : Allowance C) (ha : 1 ≤ A) (hl : l ∈ Ioo (0:ℝ) 1)
    (guard : historyCost C A k v i < l * LineWork.work v i) :
    Above C A v i :=
  high_output_abs allow ha hl.2.le
    (guard.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) hl.1.le))

theorem high_output_neg (allow : Allowance C) (ha : 1 ≤ A) (hl : l ∈ Ioo (0:ℝ) 1)
    (guard : historyCost C A k v i < l * -LineWork.work v i) :
    Above C A v i :=
  high_output_abs allow ha hl.2.le
    (guard.trans_le (mul_le_mul_of_nonneg_left (neg_le_abs _) hl.1.le))

theorem high_company (allow : Allowance C) (ha : 1 ≤ A) (hl : l ∈ Ioo (0:ℝ) 1)
    (guards : ∀ i ∈ F, historyCost C A k v i < l * LineWork.work v i) :
    ∀ i ∈ F, Above C A v i :=
  fun i hi => high_output allow ha hl (guards i hi)

end APulso.CutFlow.Trade
