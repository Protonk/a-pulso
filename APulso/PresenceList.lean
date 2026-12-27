import APulso.PresenceSum

/-! Bound all contributions to the rate at q from keeping pairs
on a short list. The choice of list may depend on q. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Finset
noncomputable section

theorem presence_list (u : State) (q : Lattice) {A : Finset Lattice} {N : ℕ}
    (size : A.card ≤ N) :
    (∑ k ∈ A, |effect u k u.val q|) ≤
      4 * ‖u.val q‖ * Real.sqrt (N * inputSquares u q) := by
  let t (p : Lattice) := ‖incoming u q p‖
  have step (k : Lattice) : |effect u k u.val q| ≤
      ‖u.val q‖ * ((t (q-k) + t (q+k)) + (t k + t (-k))) := by
    unfold effect t
    split
    · rw [abs_zero]; positivity
    · rw [presence_inputs]
      apply (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans _)
      exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
        (add_le_add (norm_add_le ..) (norm_add_le ..))) (norm_nonneg _)
  have short (e : Lattice ≃ Lattice) :
      (∑ k ∈ A, t (e k)) ≤ Real.sqrt (N * inputSquares u q) := by
    rw [← sum_image e.injective.injOn]
    have h := incoming_list u q (A.image e)
    rw [card_image_of_injective _ e.injective] at h
    have := inputSquares_nn u q
    exact (Real.le_sqrt (by unfold t; positivity) (by positivity)).mpr
      (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) this))
  apply (sum_le_sum (s := A) fun k _ => step k).trans
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib]
  have h := add_le_add (add_le_add (short (Equiv.subLeft q)) (short (Equiv.addLeft q)))
    (add_le_add (short (Equiv.refl Lattice)) (short (Equiv.neg Lattice)))
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg (u.val q))).trans_eq (by ring)

end
end APulso.Brocot
