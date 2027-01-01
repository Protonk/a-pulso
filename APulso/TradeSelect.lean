import APulso.TradeDivide
import APulso.TradeCharge

/-! At a single receiving date keep a finite list of positive exterior
contributors above their allowances. Include both signs of each key
and pay for the discarded inputs from the same work budget. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Finset
noncomputable section

variable {v : State} {F H : Finset Lattice} {C : Lattice → ℝ} {A l n r : ℝ} {k : ℕ}

private theorem positive_after (hcost : (∑ p ∈ H, |exteriorWork v F 1 p|) <
    r * signedCut v F 1) :
    signedCut v F 1 ≤ (∑' p, max (exteriorWork v F 1 p) 0) ∧
    ∃ W : Finset Lattice, Disjoint W (F ∪ H) ∧
      (∑' p, max (exteriorWork v F 1 p) 0) - r * signedCut v F 1 <
        ∑ p ∈ W, max (exteriorWork v F 1 p) 0 := by
  let f p := max (exteriorWork v F 1 p) 0
  have sm : Summable f := Summable.of_nonneg_of_le (fun _ => le_max_right ..)
    (fun _ => max_le (le_abs_self _) (abs_nonneg _)) (exterior_sum v F 1).summable.abs
  refine ⟨hasSum_le (fun _ => le_max_left ..) (exterior_sum v F 1) sm.hasSum,?_⟩
  have named : (∑ p ∈ H, f p) < r * signedCut v F 1 :=
    (sum_le_sum fun p _ => max_le (le_abs_self _) (abs_nonneg _)).trans_lt hcost
  have mask : HasSum (fun p => if p ∈ H then f p else 0) (∑ p ∈ H, f p) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := H) (fun p _ => hasSum_ite_eq p (f p))
  obtain ⟨K,large⟩ :=
    ((sm.hasSum.sub mask).eventually_const_lt (sub_lt_sub_left named (∑' p, f p))).exists
  refine ⟨K.filter (fun p => p ∉ F ∪ H),disjoint_left.mpr (fun p hp => (mem_filter.mp hp).2),?_⟩
  rw [sum_filter]
  refine large.trans_le (sum_le_sum fun p _ => ?_)
  by_cases ph : p ∈ H
  · simp [ph]
  by_cases pf : p ∈ F
  · simp [pf,ph,f,exteriorWork]
  simp [pf,ph,f]

/-- The named keys cost a fraction r of the net. Excluding every
remaining transported key at or below its allowance costs at most
another l/2, independently of the number of contributors. -/
theorem select_active (fc : ∀ p, -p ∈ F ↔ p ∈ F) (hc : ∀ p, -p ∈ H ↔ p ∈ H)
    (share : ShareBound v F 1 l k n) (allow : Allowance C) (ha : 1 ≤ A)
    (guards : ∀ i ∈ F, historyCost C A k v i < l * LineWork.work v i)
    (hcost : (∑ p ∈ H, |exteriorWork v F 1 p|) < r * signedCut v F 1) :
    ∃ L : Finset Lattice, Disjoint L (F ∪ H) ∧ (∀ p, -p ∈ L ↔ p ∈ L) ∧
      (∀ p ∈ L, Above C A v p ∧ 0 < exteriorWork v F 1 p) ∧
      (1-r-l/2)*signedCut v F 1 < (∑ p ∈ L, exteriorWork v F 1 p) ∧
      (∑' p, max (exteriorWork v F 1 p) 0) <
        (∑ p ∈ L, exteriorWork v F 1 p) + (r+l/2)*signedCut v F 1 := by
  classical
  have ne : F.Nonempty := by
    by_contra! empty
    have pos := share.cut_pos
    simp [signedCut,empty] at pos
  obtain ⟨net,W,off,large⟩ := positive_after hcost
  let K := withReflections W
  let L := K.filter fun p => Above C A v p ∧ 0 < exteriorWork v F 1 p
  have mem (p) : p ∈ L ↔ p ∈ withReflections W ∧ Above C A v p ∧ 0 < exteriorWork v F 1 p :=
    mem_filter
  refine ⟨L,disjoint_left.mpr ?_,?_,fun p hp => ((mem p).mp hp).2,?_⟩
  · intro p hp hit
    rcases mem_withReflections.mp ((mem p).mp hp).1 with h|h
    · exact disjoint_left.mp off h hit
    exact disjoint_left.mp off h (by simpa only [mem_union,fc,hc] using hit)
  · intro p
    simp only [mem,reflected_mem,Above,allow.even,
      Brocot.mirror_norm v.property.1,exteriorWork_neg v fc]
  have charge : (∑ p ∈ K, idleCharge C A F v p) < l/2 * signedCut v F 1 := by
    rw [signedCut,one_mul,div_mul_eq_mul_div,mul_sum]
    exact (idleCharge_sum allow ha F K v k).trans_lt
      (div_lt_div_of_pos_right (sum_lt_sum_of_nonempty ne guards) zero_lt_two)
  have pay : (∑ p ∈ W, max (exteriorWork v F 1 p) 0) ≤
      (∑ p ∈ L, exteriorWork v F 1 p) + ∑ p ∈ K, idleCharge C A F v p := by
    refine (sum_le_sum_of_subset_of_nonneg (show W ⊆ K from subset_union_left)
      (fun _ _ _ => le_max_right ..)).trans ?_
    rw [sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have nn := idleCharge_nn allow ha F v p
    split
    · rename_i live
      rw [max_eq_left live.2.le]
      exact le_add_of_nonneg_right nn
    rename_i skip
    rw [zero_add]
    refine max_le ?_ nn
    by_cases high : Above C A v p
    · exact (le_of_not_gt fun pos => skip ⟨high,pos⟩).trans nn
    exact exterior_le_idleCharge allow ha F high
  constructor <;> linarith only [net,large,pay,charge]

end
end APulso.CutFlow.Trade
