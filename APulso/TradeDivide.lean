import APulso.TradeMatch
import APulso.CompanyPass

/-! A fixed division with small error forces a large signed transfer
in the original direction across the two normalized intervals. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Finset Filter
noncomputable section

variable {u g : ℝ → State} {s T d : ℝ} {F H L : Finset Lattice}

theorem reflected_mem (H : Finset Lattice) (p : Lattice) :
    -p ∈ withReflections H ↔ p ∈ withReflections H := by
  simp only [mem_withReflections,neg_neg,or_comm]

theorem exteriorWork_neg (v : State) (closed : ∀ p, -p ∈ F ↔ p ∈ F) (d : ℝ) (p : Lattice) :
    exteriorWork v F d (-p) = exteriorWork v F d p := by
  unfold exteriorWork
  simp only [closed]
  split
  · rfl
  congr 1
  symm
  exact sum_bij' (fun i _ => -i) (fun i _ => -i)
    (fun i hi => (closed i).mpr hi) (fun i hi => (closed i).mpr hi)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
    (fun i _ => by rw [edge_eq,edge_eq,Brocot.orderedWork_neg])

namespace Trade

theorem paid_neg (I : Trade u s T F d) (closed : ∀ p, -p ∈ F ↔ p ∈ F) (p : Lattice) :
    I.paid (-p) = I.paid p := by
  simp only [paid,read,exteriorWork_neg _ closed]

variable (I : Trade u s T F 1) (J : Trade u s T F (-1))

private theorem masked (f : Lattice → ℝ) (H : Finset Lattice) :
    HasSum (fun p => if p ∈ H then f p else 0) (∑ p ∈ H, f p) := by
  simpa only [sum_ite_eq] using hasSum_sum (s := H)
    (fun p _ => hasSum_ite_eq p (f p))

/-- Forbid the earlier list to use H. Pay the entire earlier entry
there in place of the minimum. -/
def restricted (H : Finset Lattice) :=
  I.overlap J - (∑ p ∈ H, I.credit J p) + ∑ p ∈ H, I.paid p

theorem finite_division (run : Run u g s T) (fc : ∀ p, -p ∈ F ↔ p ∈ F)
    (hc : ∀ p, -p ∈ H ↔ p ∈ H) {δ : ℝ} (dp : 0 < δ) :
    ∃ L : Finset Lattice, Disjoint L (F ∪ H) ∧ (∀ p, -p ∈ L ↔ p ∈ L) ∧
      (∑' p, I.error J L p) < I.restricted J H + δ := by
  classical
  obtain ⟨K,large⟩ := ((I.paid_summable run).hasSum.eventually
    (lt_mem_nhds (sub_lt_self _ dp))).exists
  let L := (withReflections K).filter (fun p => p ∉ H ∧ J.paid p < I.paid p)
  have mem (p) : p ∈ L ↔ p ∈ withReflections K ∧ p ∉ H ∧ J.paid p < I.paid p := mem_filter
  refine ⟨L,disjoint_left.mpr ?_,?_,?_⟩
  · intro p hp hit
    obtain ⟨_,off,h⟩ := (mem p).mp hp
    have inside := (mem_union.mp hit).resolve_right off
    rw [I.paid_inside inside] at h
    exact h.not_ge (J.paid_nn p)
  · intro p
    rw [mem,mem,reflected_mem,hc,I.paid_neg fc,J.paid_neg fc]
  have bound := ((((I.credit_summable J run).hasSum.sub (masked (I.credit J) H)).add
    (masked I.paid H)).add ((I.paid_summable run).hasSum.sub (masked I.paid K)))
  refine lt_of_le_of_lt (hasSum_le ?_ (I.error_summable J run L).hasSum bound) ?_
  · intro p
    have n := I.paid_nn p
    have m := I.credit_nn J p
    simp only [error,mem_coe]
    by_cases ph : p ∈ H
    · have out : p ∉ L := fun h => (mem p).mp h |>.2.1 ph
      rw [if_neg out,if_pos ph,if_pos ph]
      split <;> linarith
    rw [if_neg ph,if_neg ph]
    by_cases kp : p ∈ K
    · have hit := (mem_withReflections (i := p) (S := K)).mpr (Or.inl kp)
      rw [if_pos kp,sub_self,add_zero,add_zero,sub_zero,credit]
      by_cases lt : J.paid p < I.paid p
      · rw [if_pos ((mem p).mpr ⟨hit,ph,lt⟩),min_eq_right lt.le]
      · rw [if_neg (show p ∉ L from fun h => lt ((mem p).mp h).2.2),min_eq_left (le_of_not_gt lt)]
    rw [if_neg kp]
    split
    · rename_i h
      linarith only [m,((mem p).mp h).2.2]
    · linarith
  · unfold restricted overlap
    linarith only [large]

/-- Even after debiting all positive trade on the same keys in the
second orientation, the first list supplies this much net work. -/
theorem supply (run : Run u g s T) (L : Finset Lattice) :
    1 - (∑' p, I.error J L p) ≤ ∑ p ∈ L, (I.net p - J.paid p) := by
  classical
  have select := (I.error_summable J run L).hasSum.add (masked (fun p => I.net p - J.paid p) L)
  have h : 1 ≤ (∑' p, I.error J L p) + ∑ p ∈ L, (I.net p - J.paid p) := by
    refine hasSum_le ?_ (I.net_sum run) select
    intro p
    simp only [error,mem_coe]
    by_cases hp : p ∈ L
    · simp only [hp,if_true]
      linarith
    simpa only [hp,if_false,add_zero] using I.net_le_paid run p
  linarith only [h]

/-- Low credit forces a large signed transfer from a single finite
list to F. Apply net_pass and net_source to the same list. -/
theorem pass_of_small (run : Run u g s T) (fc : ∀ p, -p ∈ F ↔ p ∈ F)
    (hc : ∀ p, -p ∈ H ↔ p ∈ H) {r : ℝ} (small : I.restricted J H < r) :
    ∃ L : Finset Lattice, Disjoint L (F ∪ H) ∧ (∀ p, -p ∈ L ↔ p ∈ L) ∧
      (∑' p, I.error J L p) < r ∧
      1-r < ∑ p ∈ L, (I.net p - J.paid p) ∧
      1-r < I.U J (fun v => flow v L F) := by
  obtain ⟨L,off,mirror,approx⟩ := I.finite_division J run fc hc (sub_pos.mpr small)
  rw [add_sub_cancel] at approx
  have near := (sub_lt_sub_left approx 1).trans_le (I.supply J run L)
  have big := near.trans_le (sum_le_sum (s := L) fun p _ => sub_le_sub_left (J.net_le_paid run p) _)
  rw [I.net_difference J run (disjoint_union_right.mp off).1] at big
  exact ⟨L,off,mirror,approx,near,big⟩

end Trade
end
end APulso.CutFlow
