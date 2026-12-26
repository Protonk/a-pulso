import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! An infinite symmetric chain admits an exact budget from row-wise
inequalities with a bounded transfer. The tail term has the correct
sign on every interval containing both sources. -/

namespace APulso
open Finset

private theorem decreasing_tail {b : ℤ → ℝ} (bound : BddAbove (Set.range b))
    (up : ∀ m : ℤ, 2 ≤ m → 2*b m ≤ b (m-1) + b (m+1))
    (m : ℤ) (hm : 1 ≤ m) : b (m+1) ≤ b m := by
  by_contra! bad
  let d := b (m+1) - b m
  have pos : 0 < d := sub_pos.mpr bad
  have h (n : ℕ) : b m + n*d ≤ b (m+n) ∧ d ≤ b (m+n+1) - b (m+n) := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      have step := up (m+n+1) (by omega)
      rw [add_sub_cancel_right] at step
      push_cast
      rw [← add_assoc m]
      constructor <;> linarith only [ih.1,ih.2,step]
  obtain ⟨L,lim⟩ := bound
  obtain ⟨n,hn⟩ := exists_nat_gt ((L-b m)/d)
  have endpt : b (m+n) ≤ L := lim (Set.mem_range_self _)
  linarith only [(div_lt_iff₀ pos).mp hn,(h n).1,endpt]

private theorem telescope (f : ℤ → ℝ) {l r : ℤ} (hl : l ≤ r) :
    ∑ m ∈ Icc l r, (f m - f (m-1)) = f r - f (l-1) := by
  induction r,hl using Int.leInduction with
  | base => simp
  | succ i hi ih =>
    have eq : Icc l (i+1) = insert (i+1) (Icc l i) := by
      ext; simp only [mem_Icc,mem_insert]; omega
    rw [eq,sum_insert (by simp), ih,add_sub_cancel_right]
    ring

/-- The two sources at ±1 pay for the whole terminal reading.
The row budget may transfer mass to its two neighbors. -/
theorem row_balance {b r : ℤ → ℝ} {C : ℝ} (nn : ∀ i, 0 ≤ r i)
    (bound : BddAbove (Set.range b))
    (row : ∀ i, r i ≤ (b (i-1)+b (i+1))/2 - b i +
      (if i = 1 then C else 0) + (if i = -1 then C else 0)) :
    ∑' i, r i ≤ 2*C := by
  have up (m : ℤ) (hm : 2 ≤ m) : 2*b m ≤ b (m-1) + b (m+1) := by
    have h := row m
    rw [if_neg (by omega),if_neg (by omega)] at h
    linarith [nn m]
  have down (m : ℤ) (hm : 2 ≤ m) : 2*b (-m) ≤ b (-(m-1)) + b (-(m+1)) := by
    have h := row (-m)
    rw [if_neg (by omega),if_neg (by omega)] at h
    rw [show -(m-1) = -m+1 by omega,show -(m+1) = -m-1 by omega]
    linarith [nn (-m)]
  apply Real.tsum_le_of_sum_le nn
  intro S
  obtain ⟨x,xl⟩ := S.finite_toSet.bddBelow
  obtain ⟨y,yl⟩ := S.finite_toSet.bddAbove
  let l := min x (-1)
  let h := max y 1
  have left : l ≤ -1 := min_le_right _ _
  have rr : 1 ≤ h := le_max_right _ _
  have contain : S ⊆ Icc l h := by
    intro i hi
    exact mem_Icc.mpr ⟨(min_le_left _ _).trans (xl hi),(yl hi).trans (le_max_left _ _)⟩
  apply (sum_le_sum_of_subset_of_nonneg contain (fun i _ _ => nn i)).trans
  let Δ (i : ℤ) := (b (i+1) - b i)/2
  have est (i : ℤ) (_ : i ∈ Icc l h) : r i ≤ Δ i - Δ (i-1) +
      (if i = 1 then C else 0) + (if i = -1 then C else 0) := by
    unfold Δ
    rw [sub_add_cancel]
    linarith only [row i]
  apply (sum_le_sum est).trans
  rw [sum_add_distrib,sum_add_distrib,telescope Δ (by omega),
    sum_ite_eq',sum_ite_eq',if_pos (mem_Icc.mpr ⟨by omega,rr⟩),
    if_pos (mem_Icc.mpr ⟨left,by omega⟩)]
  have lb : BddAbove (Set.range fun i => b (-i)) := by
    exact bound.mono (by rintro _ ⟨i,rfl⟩; exact ⟨-i,rfl⟩)
  have bl := decreasing_tail lb down (-l) (by omega)
  rw [show -(-l+1) = l-1 by omega,neg_neg] at bl
  unfold Δ
  rw [sub_add_cancel]
  linarith only [bl,decreasing_tail bound up h rr]

end APulso
