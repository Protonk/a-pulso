import APulso.HistoryRelative
import APulso.ThirteenInputs

/-! Read the cuts at the dates of the chosen orders. A row can occur
at more than one date, so the bounds apply separately to each receipt. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Finset
open Set (Ioo Icc)
noncomputable section

variable {u g : ℝ → State} {s b₀ a b T A l ε : ℝ} {V B C : Lattice → ℝ} {k : ℕ}

private theorem Present.participant {v : State} {p i m : Lattice} (hit : Present C A v p i)
    (hm : m ∈ ({i,p,i-p} : Finset Lattice)) : Above C A v m := by
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact hit.1
  · exact hit.2.1
  · exact hit.2.2

/-- Either sign of a retained order on the window gives cuts at its
output and both inputs. At any earlier B order into one of these
rows, all three participants have their own cuts using V. -/
theorem Present.levels {x : ℝ} {p i : Lattice} (hit : Present C A (u x) p i)
    (orders : Orders u g s b₀ T V B A l ε k)
    (prior : ∀ {i z}, z ∈ Ioo a b → Above C A (u z) i → EarlierOrder u g s b₀ z B A l ε k i)
    (hx : x ∈ Ioo a b) (stop : b ≤ T) :
    ∀ m ∈ ({i,p,i-p} : Finset Lattice), ReceiptLevels u g b₀ x B A l ε k m ∧
      ∀ w ∈ Ioo b₀ x, ∀ q, Present B A (u w) q m →
        ∀ n ∈ ({m,q,m-q} : Finset Lattice), ReceiptLevels u g b₀ w V A l ε k n := by
  have xt := hx.2.trans_le stop
  intro m hm
  refine ⟨(prior hx (hit.participant hm)).levels orders.run orders.cutoff xt
    orders.allowance orders.factor orders.fraction orders.accuracy.1,?_⟩
  intro w hw q earlier n hn
  have wt := hw.2.trans xt
  exact (orders.earlier ⟨hw.1,wt⟩ (earlier.participant hn)).levels orders.run orders.cutoff wt
    orders.inventory.toAllowance orders.factor orders.fraction orders.accuracy.1

variable {ι : Type*} {J : Finset ι} {H D : Finset Lattice} {i p : ι → Lattice}
    {x : ι → ℝ} {receive : ι → Bool}

private theorem branchKey_mem (i p : ι → Lattice) (j : ι × Fin 3) :
    branchKey i p j ∈ ({i j.1,p j.1,i j.1-p j.1} : Finset Lattice) := by
  rcases j with ⟨j,n⟩
  fin_cases n <;> simp [branchKey]

/-- Apply the two tests to any displayed assignment. The dates w
and the transported keys p and q are inputs to this theorem. -/
theorem FreshOrders.levels {w : ι × Fin 3 → ℝ} {q : ι × Fin 3 → Lattice}
    {H' : Finset Lattice} {receive' : ι × Fin 3 → Bool}
    (hp : FreshOrders u C A J H i x receive p)
    (orders : Orders u g s b₀ T V B A l ε k)
    (prior : ∀ {i z}, z ∈ Ioo a b → Above C A (u z) i → EarlierOrder u g s b₀ z B A l ε k i)
    (live : ∀ j ∈ J, x j ∈ Ioo a b) (stop : b ≤ T)
    (early : ∀ j ∈ branches J, w j ∈ Ioo b₀ (x j.1))
    (hq : FreshOrders u B A (branches J) H' (branchKey i p) w receive' q) :
    (∀ j ∈ branches J, ReceiptLevels u g b₀ (x j.1) B A l ε k (branchKey i p j)) ∧
    (∀ j ∈ branches (branches J), ReceiptLevels u g b₀ (w j.1) V A l ε k
      (branchKey (branchKey i p) q j)) := by
  have cuts (j) (hj : j ∈ branches J) :=
    (hp.present j.1 (mem_product.mp hj).1).levels orders prior
      (live j.1 (mem_product.mp hj).1) stop _ (branchKey_mem i p j)
  refine ⟨fun j hj => (cuts j hj).1,?_⟩
  intro j hj
  have mem := (mem_product.mp hj).1
  exact (cuts j.1 mem).2 _ (early _ mem) _ (hq.present _ mem) _ (branchKey_mem _ _ j)

/-- Keep the exact thirteen orders, their dates and the named union D.
The cuts concern each branch at its deadline. They do not prescribe
which earlier positive edge is chosen to witness that branch. -/
theorem ThirteenUsing.levels (used : ThirteenUsing u g s b₀ A V B C J H i x receive D)
    (orders : Orders u g s b₀ T V B A l ε k)
    (prior : ∀ {i z}, z ∈ Ioo a b → Above C A (u z) i → EarlierOrder u g s b₀ z B A l ε k i)
    (live : ∀ j ∈ J, x j ∈ Ioo a b) (stop : b ≤ T) :
    ∃ p w q y d,
      FreshOrders u C A J H i x receive p ∧
      (∀ j ∈ branches J, w j ∈ Ioo b₀ (x j.1) ∧
        ∀ a ∈ Icc s b₀, 0 < receiving u g a (w j) (branchKey i p j)) ∧
      FreshOrders u B A (branches J) (H ∪ usedInputs J i p) (branchKey i p) w (fun _ => true) q ∧
      (∀ j ∈ branches (branches J), y j ∈ Ioo b₀ (w j.1) ∧
        ∀ a ∈ Icc s b₀, 0 < receiving u g a (y j) (branchKey (branchKey i p) q j)) ∧
      FreshOrders u V A (branches (branches J))
        (H ∪ usedInputs J i p ∪ usedInputs (branches J) (branchKey i p) q)
        (branchKey (branchKey i p) q) y (fun _ => true) d ∧
      D = usedInputs J i p ∪ usedInputs (branches J) (branchKey i p) q ∪
        usedInputs (branches (branches J)) (branchKey (branchKey i p) q) d ∧
      (∀ j ∈ branches J, ReceiptLevels u g b₀ (x j.1) B A l ε k (branchKey i p j)) ∧
      (∀ j ∈ branches (branches J), ReceiptLevels u g b₀ (w j.1) V A l ε k
        (branchKey (branchKey i p) q j)) := by
  obtain ⟨p,w,q,y,d,hp,hw,hq,hy,hd,eq⟩ := used
  exact ⟨p,w,q,y,d,hp,hw,hq,hy,hd,eq,hp.levels orders prior live stop (fun j hj => (hw j hj).1) hq⟩

end
end APulso.CutFlow
