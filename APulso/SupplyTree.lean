import Mathlib.Data.Finset.Card

/-! A node names a row at a date. Its name can identify opposite keys.
Only names of children at binary branchings are recorded. The rank
of a relay decreases without consuming a level of binary branching. -/

namespace APulso.SupplyTree
open Finset

variable {Node Key : Type*} [DecidableEq Key]

def count : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 + 2 * count n

theorem count_eq (d : ℕ) : count d + 2 = 2^(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [count, Nat.pow_succ, ← ih]; omega

inductive History (key : Node → Key) (split : Node → Node → Node → Prop) :
    ℕ → Node → Finset Key → Prop where
  | stop (x : Node) : History key split 0 x ∅
  | left {d x p q S} (step : split x p q) (h : History key split (d+1) p S) :
      History key split (d+1) x S
  | right {d x p q S} (step : split x p q) (h : History key split (d+1) q S) :
      History key split (d+1) x S
  | both {d x p q S T} (step : split x p q)
      (hp : History key split d p S) (hq : History key split d q T) :
      History key split (d+1) x (insert (key p) (insert (key q) (S ∪ T)))

variable {key : Node → Key} {split : Node → Node → Node → Prop}
  {marked : ℕ → ℕ → Node → Prop} {K : ℕ}

/-- At any positive rank one can avoid a prescribed finite set of names.
The first alternative spends one level at both parents. The other two
allow one parent to keep the level and decrease the rank. -/
def Choice (key : Node → Key) (split : Node → Node → Node → Prop)
    (marked : ℕ → ℕ → Node → Prop) (K : ℕ) : Prop :=
  ∀ d n x, marked (d+1) (n+1) x → ∀ F : Finset Key, F.card ≤ K →
    ∃ p q, split x p q ∧ key p ≠ key q ∧ key p ∉ F ∧ key q ∉ F ∧
      (((∃ i, marked d i p) ∧ (∃ i, marked d i q)) ∨
        marked (d+1) n p ∨ marked (d+1) n q)

/-- The record has its full cardinality even when names can be reused at
different dates. The construction can also avoid an initial list. -/
theorem distinct (choose : Choice key split marked K)
    (empty : ∀ d x, ¬marked (d+1) 0 x) (d n : ℕ)
    (x : Node) (hx : marked d n x) (F : Finset Key) (room : F.card + count d ≤ K) :
    ∃ S, History key split d x S ∧ S.card = count d ∧ ∀ y ∈ S, y ∉ F := by
  induction d generalizing n x F with
  | zero => exact ⟨∅, .stop _, rfl, by simp⟩
  | succ d child =>
    rw [count] at room
    induction n generalizing x with
    | zero => exact (empty d x hx).elim
    | succ n relay =>
      obtain ⟨p,q,step,ne,fp,fq,branch | hp | hq⟩ :=
        choose d n x hx F (by omega)
      · obtain ⟨⟨i,hi⟩, j,hj⟩ := branch
        let A := insert (key p) (insert (key q) F)
        have ca : A.card = F.card + 2 := by
          simp only [A, card_insert_of_notMem (show key p ∉ insert (key q) F by simp [ne, fp]),
            card_insert_of_notMem fq]
        obtain ⟨S,hs,cs,fs⟩ := child i p hi A (by omega)
        have cu := card_union_le A S
        obtain ⟨T,ht,ct,ft⟩ := child j q hj (A ∪ S) (by omega)
        simp only [A, mem_insert, mem_union, not_or] at fs ft
        have dis : Disjoint S T := disjoint_left.mpr fun y ys yt => (ft y yt).2 ys
        have np : key p ∉ S ∪ T := by
          rintro h
          exact (mem_union.mp h).elim (fun m => (fs _ m).1 rfl) (fun m => (ft _ m).1.1 rfl)
        have nq : key q ∉ S ∪ T := by
          rintro h
          exact (mem_union.mp h).elim (fun m => (fs _ m).2.1 rfl) (fun m => (ft _ m).1.2.1 rfl)
        refine ⟨_, .both step hs ht, ?_, ?_⟩
        · rw [card_insert_of_notMem (by simp [ne, np]), card_insert_of_notMem nq,
            card_union_of_disjoint dis, count, cs, ct]
          omega
        intro y hy
        simp only [mem_insert, mem_union] at hy
        rcases hy with rfl | rfl | ys | yt
        · exact fp
        · exact fq
        · exact (fs y ys).2.2
        · exact (ft y yt).1.2.2
      · obtain ⟨S,h,c,f⟩ := relay p hp
        exact ⟨S,.left step h,c,f⟩
      · obtain ⟨S,h,c,f⟩ := relay q hq
        exact ⟨S,.right step h,c,f⟩

end APulso.SupplyTree
