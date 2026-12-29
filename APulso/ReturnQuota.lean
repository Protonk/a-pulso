import APulso.ReturnLine

/-! At one nonzero output, charge a union of residue classes modulo ℤk
by its number of labels and the squared bounds on the ordered inputs. -/

namespace APulso.ReturnQuota
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open FourierProducts Brocot Finset

/-- Assign each selected input to one label. Overlap between labels is
allowed, and no selected class has to contain all of its members. -/
theorem reciprocal_sum {k : Lattice} (hk : k ≠ 0) (S R : Finset Lattice)
    (cover : ∀ q ∈ S, ∃ a ∈ R, ∃ j : ℤ, q = a + j • k) :
    (∑ q ∈ S, 1 / incomingDecay k q) ≤ 8 * (R.card : ℝ) / length k ^ 2 := by
  choose! label mem step using cover
  have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap hk)
  apply (le_div_iff₀' (sq_pos_of_pos pos)).mpr
  rw [mul_sum]
  simp_rw [← mul_div_assoc, mul_one]
  rw [← sum_fiberwise_of_maps_to mem]
  refine le_trans (b := ∑ _a ∈ R, (8 : ℝ)) (sum_le_sum fun a _ => ?_) ?_
  · apply ReturnLine.bound (q₀ := a) hk
    intro q hq
    obtain ⟨hs, rfl⟩ := mem_filter.mp hq
    exact step q hs
  · rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The two parts of the heat rate are bounded by the same full
input sum after exchanging q and k−q. The set S may be asymmetric. -/
theorem weighted_sum (u : State) (k : Lattice) (S : Finset Lattice) :
    (∑ q ∈ S, incomingDecay k q * (‖u.val q‖ * ‖u.val (k-q)‖)^2) ≤
      2 * inputSquares u k := by
  have rev := inputSquares_bound u k (S.image (Equiv.subLeft k))
  rw [sum_image (Equiv.subLeft k).injective.injOn] at rev
  simp only [Equiv.subLeft_apply, sub_sub_cancel] at rev
  rw [two_mul]
  refine le_trans ?_ (add_le_add (inputSquares_bound u k S) rev)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  simp only [incomingDecay, profile, pow_one]
  exact le_of_eq (by ring)

/-- A bound on the absolute product mass deleted at k, uniform over
the choice of the labels and the number of points in each class. -/
theorem local_bound (u : State) {k : Lattice} (hk : k ≠ 0) (S R : Finset Lattice)
    (cover : ∀ q ∈ S, ∃ a ∈ R, ∃ j : ℤ, q = a + j • k) :
    (∑ q ∈ S, ‖u.val q‖ * ‖u.val (k-q)‖)^2 ≤
      (16 * (R.card : ℝ) / length k ^ 2) * Brocot.inputSquares u k := by
  have pos (q : Lattice) : 0 < incomingDecay k q := by
    have h : 0 < length k := zero_lt_one.trans_le (frequency_gap hk)
    linarith only [ReturnLine.split k q q, sq_pos_of_pos h,
      sq_nonneg (length (q-q)), sq_nonneg (length (q+q-k))]
  calc
    _ ≤ (∑ q ∈ S, 1 / incomingDecay k q) *
        ∑ q ∈ S, incomingDecay k q * (‖u.val q‖ * ‖u.val (k-q)‖)^2 := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun q _ => (one_div_pos.mpr (pos q)).le
      · exact fun q _ => mul_nonneg (pos q).le (sq_nonneg _)
      · intro q _
        rw [one_div, inv_mul_cancel_left₀ (pos q).ne']
    _ ≤ (8 * (R.card : ℝ) / length k ^ 2) * (2 * inputSquares u k) :=
      mul_le_mul (reciprocal_sum hk S R cover) (weighted_sum u k S)
        (sum_nonneg fun q _ => mul_nonneg (pos q).le (sq_nonneg _)) (by positivity)
    _ = _ := by ring

end APulso.ReturnQuota
