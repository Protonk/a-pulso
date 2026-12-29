import APulso.ResidueEarlier
import APulso.ResidueLocal

/-! The large-component test (41) controls the absolute cost of all
sparse orders at this one output and date. Use any earlier eligibility
sets. The result applies also before the final stage of a receipt. -/

namespace APulso.ResiduePoint
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot SupplyBound FourierProducts SquarePacking RelaySource Set
open scoped Classical InnerProductSpace
noncomputable section

/-- All eligible positive pairs, with both orders tested in direction e. -/
def positive (x : State) (k : Lattice) (e : CVec) (P Q : Set Lattice) : Set Lattice :=
  {q | q ∈ eligible k P Q ∧ 0 < along e (combined x (k-q) q)}

/-- The constant mask records just this one set. The test of a shorter
key always uses the original positive pairs as its ambient set. -/
def surviving (B : Finset ℕ) (n : ℕ) (x : State) (k : Lattice) (e : CVec)
    (P Q : Set Lattice) : Set Lattice :=
  ResidueEarlier.survivors B 1 n (fun _ _ => positive x k e P Q) 0 k

variable {B : Finset ℕ} {n : ℕ} {x : State} {k q : Lattice} {e : CVec}
  {P Q : Set Lattice} {δ η M : ℝ}

theorem positive_reverse (h : q ∈ positive x k e P Q) : k-q ∈ positive x k e P Q := by
  refine ⟨SupplyLabels.eligible_swap _ _ _ _ h.1, ?_⟩
  have eq : combined x (k-(k-q)) (k-q) = combined x (k-q) q := by
    simp only [combined, sub_sub_cancel, add_comm q (k-q), sub_add_cancel]
    exact add_comm _ _
  rw [eq]
  exact h.2

theorem reverse (h : q ∈ surviving B n x k e P Q) : k-q ∈ surviving B n x k e P Q :=
  ⟨positive_reverse h.1, fun a => h.2 ⟨by simpa using a.2, a.1⟩⟩

theorem distinct (h : q ∈ positive x k e P Q) : k-q ≠ q := by
  have pos := h.2
  intro eq
  simp [combined, incoming, advectTerm, eq, x.property.1.2.2, projection, along] at pos

/-- One of the two orders witnesses all the bases simultaneously. -/
theorem witness (h : q ∈ surviving B n x k e P Q) :
    ∃ j ∈ surviving B n x k e P Q, (j = q ∨ j = k-q) ∧
      ∀ b ∈ B, ¬ResidueTree.Sparse b 1 n (ResidueMask.shorter (positive x k e P Q) k)
        (short (k,j)) := by
  obtain ⟨j,eq,_,good⟩ := ResidueEarlier.witness (S := fun _ _ => positive x k e P Q)
    (r := 0) (q := q) (k := k) (B := B) (a := 1) (D := n) positive_reverse h
  refine ⟨j,?_,eq,good⟩
  rcases eq with rfl | rfl
  · exact h
  exact reverse h

/-- Retain the original sign on all surviving pairs. The parameter M
bounds the loss from the sparse orders at the same output and date. -/
theorem retained (hb : ∀ b ∈ B, 2 ≤ b) (hk : k ≠ 0) (he : ‖e‖ ≤ 1) (hm : 0 ≤ M)
    (budget : 16 * ResidueBases.cost B 1 n ≤ (δ*M)^2) (hd : 0 < δ)
    (pass : M * Real.sqrt (length k * inputSquares x k) < along e (bilinear x.val x.val k))
    (loss : (∑' q, (eligible k P Q)ᶜ.indicator (fun p => ‖incoming x k p‖) q) <
      η * along e (bilinear x.val x.val k)) :
    (1-η-δ) * along e (bilinear x.val x.val k) <
      along e (SupplyLabels.total x k (surviving B n x k e P Q)) := by
  let S := fun (_ : ℝ) (_ : Lattice) => positive x k e P Q
  let T := ResidueMask.thin B 1 n S 0
  let A := surviving B n x k e P Q
  let G := eligible k P Q
  have sub : A ⊆ G := fun _ h => h.1.1
  have symm : ∀ p ∈ G \ A, k-p ∈ G \ A := by
    rintro p ⟨hp,no⟩
    exact ⟨SupplyLabels.eligible_swap _ _ _ _ hp, fun h => no (by simpa using reverse h)⟩
  have cap := ResidueEligible.covered x he (G \ A) T symm (by
    intro p hp pos
    by_contra no
    exact hp.2 ⟨⟨hp.1,pos⟩,no⟩)
  have cheap : d x T k < δ * along e (bilinear x.val x.val k) :=
    ResidueLocal.small x hk (ResidueMask.linear hb n S 0)
      (ResidueBases.cost_pos hb 1 n).le hm budget hd pass
  have full := SupplyLabels.deficit x k he G ∅
  simp only [notMem_empty, if_false, tsum_zero, add_zero, sdiff_empty] at full
  rw [ResidueRemainder.split _ _ sub] at full
  have add (a b : CVec) : along e (a+b) = along e a + along e b := by simp [along, inner_add_right]
  rw [add] at full
  change (1-η-δ) * along e (bilinear x.val x.val k) < along e (SupplyLabels.total x k A)
  unfold G at cap full
  linarith only [loss,cap,full,cheap]

/-- Choose the order with a single shorter key that passes in every
requested base, preserving the original two eligibility tests. -/
theorem pair (hb : ∀ b ∈ B, 2 ≤ b) (hk : k ≠ 0) (he : ‖e‖ ≤ 1) (hm : 0 ≤ M)
    (budget : 16 * ResidueBases.cost B 1 n ≤ (δ*M)^2) (hd : 0 < δ) (slack : η+δ < 1)
    (pass : M * Real.sqrt (length k * inputSquares x k) < along e (bilinear x.val x.val k))
    (loss : (∑' q, (eligible k P Q)ᶜ.indicator (fun p => ‖incoming x k p‖) q) <
      η * along e (bilinear x.val x.val k)) :
    ∃ q ∈ surviving B n x k e P Q, q ∈ eligible k P Q ∧ k-q ≠ q ∧
      0 < along e (combined x (k-q) q) ∧
      ∀ b ∈ B, ¬ResidueTree.Sparse b 1 n (ResidueMask.shorter (positive x k e P Q) k)
        (short (k,q)) := by
  have pos := (mul_nonneg hm (Real.sqrt_nonneg _)).trans_lt pass
  have live := (mul_pos (by linarith only [slack] : 0 < 1-η-δ) pos).trans
    (retained hb hk he hm budget hd pass loss)
  obtain ⟨q,hq,_⟩ := SupplyLabels.combined_positive (fun _ h => reverse h) live
  obtain ⟨p,hp,_,all⟩ := witness hq
  exact ⟨p,hp,hp.1.1,distinct hp.1,hp.1.2,all⟩

end
end APulso.ResiduePoint
