import APulso.DonorTest

/-! Reassigning work between the two input orders of a fixed recipient
preserves the tests that count both inputs. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
noncomputable section

private theorem sum_of_pairs {q : Lattice} {a b : Lattice → ℝ} {w : ℝ}
    (ha : HasSum a w) (hb : Summable b)
    (pairs : ∀ p, b p + b (q-p) = a p + a (q-p)) : HasSum b w := by
  have left := ha.add ((Equiv.subLeft q).hasSum_iff.mpr ha)
  have right := hb.hasSum.add ((Equiv.subLeft q).hasSum_iff.mpr hb.hasSum)
  have eq := right.unique (left.congr_fun pairs)
  exact (show (∑' p, b p) = w by linarith only [eq]) ▸ hb.hasSum

/-- Preserve each combined input at q. The row work, the effect of
removing both signs of any key, and the signed donor test all stay fixed.
The replacement needs only summability at this recipient. -/
theorem combined_inputs (u : State) (q : Lattice) {b : Lattice → ℝ}
    (hb : Summable b)
    (pairs : ∀ p, b p + b (q-p) = orderedWork u q p + orderedWork u q (q-p)) :
    HasSum b (rowWork u q) ∧
    (∀ k, b k + b (q-k) + (b (-k) + b (q+k)) = effect u k u.val q) ∧
    HasSum (fun p => b p - (donorPart u p (b p) + donorPart u (q-p) (b p)))
      (sameSide u q) := by
  refine ⟨sum_of_pairs (orderedWork_sum u q) hb pairs, ?_, ?_⟩
  · intro k
    rw [pairs k, ← sub_neg_eq_add q k, pairs (-k), sub_neg_eq_add, ← presence_terms]
    unfold orderedWork
    ring
  · apply sum_of_pairs (q := q) (sameSide_sum u q)
    · refine Summable.of_norm_bounded hb.abs ?_
      intro p
      rw [Real.norm_eq_abs]
      unfold donorPart
      split_ifs <;> simp
    · intro p
      rw [sub_sub_cancel]
      unfold donorPart
      split_ifs <;> linarith only [pairs p]

end
end APulso.Brocot
