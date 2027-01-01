import APulso.TradeFixed
import APulso.TradeGap

/-! After crediting the return trade keep only suppliers with a
positive remainder. The same sublist has one earlier signed payment
from outside the sublist, the company and the retired keys. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Finset
noncomputable section

variable {u g : ℝ → State} {s T b₀ d e m : ℝ} {L F U : Finset Lattice} {C : Lattice → ℝ}

/-- Keeping the better side on L costs less than one extra percent
of normalized work compared to the best split on the whole lattice. -/
theorem FixedSupply.division (h : FixedSupply u b₀ d e m C L F U)
    (run : Run u g s T) (I : Trade u s T F 1) (J : Trade u s T F (-1))
    (inside : Icc I.a I.b ⊆ Ioo d e) :
    (∑' p, I.error J (L.filter fun p => J.paid p < I.paid p) p) < I.overlap J + 1/100 :=
  I.division_gap J run (I.paid_gap run (positive_cont run I.start I.span.le I.stop F)
    (fun q hq => h.gap q (inside hq)))

theorem FixedSupply.remainder (h : FixedSupply u b₀ d e m C L F U)
    (run : Run u g s T) (sb : s ≤ b₀) (bd : b₀ ≤ d) (et : e ≤ T) (mp : 0 < m)
    (fc : ∀ p, -p ∈ F ↔ p ∈ F) (I : Trade u s T F 1) (J : Trade u s T F (-1))
    (inside : Icc I.a I.b ⊆ Ioo d e) (small : I.overlap J < 1/2) :
    ∃ D ⊆ L, D.Nonempty ∧ (∀ p, -p ∈ D ↔ p ∈ D) ∧
      25450600 < (D.image fun p => ({p,-p} : Finset Lattice)).card ∧
      (∀ p ∈ D, J.paid p < I.net p) ∧
      (∑' p, I.error J D p) < I.overlap J + 1/100 ∧
      49/100 < (∑ p ∈ D, (I.net p - J.paid p)) ∧
      PriorCover (fun q => boundaryIn (u q) D (F ∪ U)) (fun q => m * traffic (u q) D (F ∪ U))
        b₀ I.a I.b (99/100 * (∑ p ∈ D, ‖(u I.b).val p‖^2) +
          m * ∫ q in b₀..I.a, traffic (u q) D (F ∪ U)) := by
  classical
  let D := L.filter fun p => J.paid p < I.paid p
  have sub : D ⊆ L := filter_subset ..
  have near : (∑' p, I.error J D p) < I.overlap J + 1/100 := h.division run I J inside
  have enough : 49/100 < ∑ p ∈ D, (I.net p - J.paid p) :=
    lt_of_lt_of_le (by linarith only [near,small]) (I.supply J run D)
  have eq := (I.supply_on run (fun q hq => h.live q (inside hq))).2
  have ne : D.Nonempty := by
    by_contra! h'
    rw [h',sum_empty] at enough
    norm_num at enough
  refine ⟨D,sub,ne,?_,?_,?_,near,enough,h.cover run sb bd et mp sub ne I.span inside⟩
  · intro p
    simp only [D,mem_filter,h.mirror,I.paid_neg fc,J.paid_neg fc]
  · obtain ⟨k,n,big,share⟩ := h.budget
    have cap := I.named_paid run (n := n) (k := k) (l := 1/100)
      (fun q hq => share q (inside hq)) ne
    have charge (p) (_ : p ∈ D) : I.net p - J.paid p ≤ I.paid p :=
      (sub_le_self _ (J.paid_nn p)).trans (I.net_le_paid run p)
    have mass := enough.trans_le ((sum_le_sum charge).trans
      (sum_le_sum_of_subset_of_nonneg (show D ⊆ withReflections D from subset_union_left)
        (fun p _ _ => I.paid_nn p)))
    apply lt_of_not_ge
    intro few
    exact mass.not_ge (cap.le.trans ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr few) zero_le_two) (Nat.cast_nonneg _)))
          (by norm_num : (0:ℝ) ≤ 1/100)).trans (remainder_cap big)))
  intro p hp
  rw [eq p (sub hp)]
  exact (mem_filter.mp hp).2

end
end APulso.CutFlow.Trade
