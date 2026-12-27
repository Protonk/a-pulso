import APulso.BrocotRise
import Toromi.GlobalControlSymbol

/-! What can a chosen set of Fourier rows contribute to slope production?
Remove those rows from both inputs and the output pairing. The cost
below depends on their number, uniformly in their locations. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset
open scoped InnerProductSpace
noncomputable section

/-- Conjugate rows are kept or removed together. -/
structure Rows where
  keys : Finset Lattice
  paired : ∀ k, -k ∈ keys ↔ k ∈ keys

private def selected (S : Rows) (u : State) : State := by
  refine ⟨fun k => if k ∈ S.keys then u.val k else 0, ?_, ?_⟩
  · let w := fun k => if k ∈ S.keys then (1:ℝ) else 0
    have even (k : Lattice) : w (-k) = w k := by simp [w, S.paired]
    simpa [w, ite_smul] using MildState.even_weight w even u.property.1
  · apply summable_of_ne_finset_zero (s := S.keys)
    intro k hk
    simp [profile,hk]

def omitRows (S : Rows) (u : State) : State :=
  ⟨u.val - (selected S u).val, SuccessorStrong.admissible_sub u.property.1 (selected S u).property.1,
    SuccessorStrong.regular_sub u.property.2 (selected S u).property.2⟩

theorem omitRows_apply (S : Rows) (u : State) (k : Lattice) :
    (omitRows S u).val k = if k ∈ S.keys then 0 else u.val k := by
  by_cases h : k ∈ S.keys <;> simp [omitRows,selected,h]

private theorem selected_row (S : Rows) (u : State) (k : Lattice) :
    (selected S u).val k = if k ∈ S.keys then u.val k else 0 := by rfl

private theorem conv (x y : State) : converges x.val y.val :=
  convolution_converges (lower_order x.property.1.1 (by decide : 0 ≤ 5) x.property.2)
    (lower_order y.property.1.1 (by decide : 1 ≤ 5) y.property.2)

private theorem paired_cut (S : Rows) (u v : State) (k : Lattice)
    (hv : ∀ j, ‖v.val j‖ ≤ ‖u.val j‖) :
    ‖bilinear (selected S u).val v.val k + bilinear v.val (selected S u).val k‖ ≤
      length k * ∑ p ∈ S.keys, ‖u.val p‖ * ‖u.val (k-p)‖ := by
  apply (paired_mode (selected S u) v k).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold LocalH3.envelope
  rw [tsum_eq_sum (s := S.keys) (fun p hp => by simp [selected_row,hp])]
  exact sum_le_sum fun p hp => by
    rw [selected_row, if_pos hp]
    exact mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _)

theorem mixed_mode (S : Rows) (u : State) (k : Lattice) :
    ‖bilinear u.val u.val k - bilinear (omitRows S u).val (omitRows S u).val k‖ ≤
      2 * (length k * ∑ p ∈ S.keys, ‖u.val p‖ * ‖u.val (k-p)‖) := by
  let l := selected S u
  let h := omitRows S u
  have e : h.val + l.val = u.val := sub_add_cancel _ _
  have r := subtract_vector_fields h.val l.val (conv h h) (conv h l) (conv l h) (conv l l) k
  rw [e] at r
  have a := paired_cut S u h k (by intro j; rw [show h = omitRows S u from rfl, omitRows_apply]; split <;> simp)
  have b := paired_cut S u l k (by intro j; unfold l; rw [selected_row]; split <;> simp)
  rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at b
  rw [r, add_comm (bilinear h.val l.val k)]
  exact (norm_add_le ..).trans (by
    unfold l at *
    linarith [norm_nonneg (bilinear (selected S u).val (selected S u).val k)])

theorem squares (u : State) (j : ℕ) (hj : j ≤ 5) :
    HasSum (fun k => profile j u.val k ^ 2) (sizeAt j u.val ^ 2) := by
  unfold sizeAt totalSize
  rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  exact (lower_order u.property.1.1 hj u.property.2).hasSum

private theorem zero_squares (u : State) :
    HasSum (fun k => ‖u.val k‖ ^ 2) (energy u) := by
  simpa [profile,energy_eq] using squares u 0 (by decide)

def bill (u : State) (r : Lattice) : ℝ :=
  2 * (slopeSize u * ‖u.val r‖ ^ 2 + energy u * profile 1 u.val r ^ 2)

theorem bill_sum (u : State) : HasSum (bill u) (4 * energy u * slopeSize u) := by
  have h := (((zero_squares u).mul_left (slopeSize u)).add
    ((squares u 1 (by decide)).mul_left (energy u))).mul_left 2
  rw [show 4 * energy u * slopeSize u =
    2 * (slopeSize u * energy u + energy u * sizeAt 1 u.val ^ 2) by unfold slopeSize; ring]
  exact h

private theorem shift (k p : Lattice) : length k ≤ length p + length (k-p) := by
  have h : vector k = vector p + vector (k-p) := by
    ext i
    fin_cases i <;> simp [vector]
  unfold length
  rw [h]
  exact norm_add_le ..

theorem part_bound (u : State) (k : Lattice) (S : Finset Lattice) :
    (length k * ∑ p ∈ S, ‖u.val p‖ * ‖u.val (k-p)‖) ^ 2 ≤
      ∑ p ∈ S, bill u (k-p) := by
  let a := ∑ p ∈ S, profile 1 u.val p * ‖u.val (k-p)‖
  let b := ∑ p ∈ S, ‖u.val p‖ * profile 1 u.val (k-p)
  have step : length k * (∑ p ∈ S, ‖u.val p‖ * ‖u.val (k-p)‖) ≤ a + b := by
    unfold a b
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    simp only [profile,pow_one]
    convert mul_le_mul_of_nonneg_right (shift k p)
      (mul_nonneg (norm_nonneg (u.val p)) (norm_nonneg (u.val (k-p)))) using 1
    ring
  have bound {f : Lattice → ℝ} {v : ℝ} (h : HasSum (fun k => f k ^ 2) v) :
      (∑ k ∈ S, f k ^ 2) ≤ v :=
    (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans h.tsum_eq.le
  have hA : a^2 ≤ slopeSize u * ∑ p ∈ S, ‖u.val (k-p)‖^2 :=
    (sum_mul_sq_le_sq_mul_sq S _ _).trans (mul_le_mul_of_nonneg_right
      (bound (squares u 1 (by decide))) (by positivity))
  have hB : b^2 ≤ energy u * ∑ p ∈ S, profile 1 u.val (k-p)^2 :=
    (sum_mul_sq_le_sq_mul_sq S _ _).trans (mul_le_mul_of_nonneg_right
      (bound (f := fun k => ‖u.val k‖) (zero_squares u)) (by positivity))
  apply (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (by positivity)) step 2).trans
  unfold bill
  rw [← mul_sum,sum_add_distrib, ← mul_sum, ← mul_sum]
  nlinarith only [hA,hB,sq_nonneg (a-b)]

theorem full_bound (u : State) (k : Lattice) :
    ‖bilinear u.val u.val k‖ ^ 2 ≤ 4 * energy u * slopeSize u := by
  have h := lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2
  apply (pow_le_pow_left₀ (norm_nonneg _) (LocalH3.pointwise h h u.property.1.2.2 k) 2).trans
  unfold LocalH3.envelope
  by_cases s : Summable (fun p => ‖u.val p‖ * ‖u.val (k-p)‖)
  · have hb : HasSum (fun p => bill u (k-p)) (4 * energy u * slopeSize u) :=
      (Equiv.subLeft k).hasSum_iff.mpr (bill_sum u)
    exact tendsto_le_of_eventuallyLE ((s.hasSum.const_mul (length k)).pow 2) hb
      (Filter.Eventually.of_forall (part_bound u k))
  · rw [tsum_eq_zero_of_not_summable s, mul_zero,zero_pow (by decide : 2 ≠ 0)]
    have := energy_nn u
    unfold slopeSize
    positivity

private def charge (u : State) (p k : Lattice) : ℝ :=
  (if k = p then 4 * energy u * slopeSize u else 0) + 4 * bill u (k-p)

private theorem charge_sum (u : State) (p : Lattice) :
    HasSum (charge u p) (20 * energy u * slopeSize u) := by
  have h : HasSum (fun k => bill u (k-p)) (4 * energy u * slopeSize u) :=
    (Equiv.subRight p).hasSum_iff.mpr (bill_sum u)
  rw [show 20 * energy u * slopeSize u =
    4 * energy u * slopeSize u + 4 * (4 * energy u * slopeSize u) by ring]
  exact (hasSum_ite_eq p _).add (h.mul_left 4)

private theorem forcing (S : Rows) (u : State) (k : Lattice) :
    (if k ∈ S.keys then ‖bilinear u.val u.val k‖ ^ 2 else
      ‖bilinear u.val u.val k - bilinear (omitRows S u).val (omitRows S u).val k‖ ^ 2) ≤
      ∑ p ∈ S.keys, charge u p k := by
  unfold charge
  rw [sum_add_distrib, sum_ite_eq, ← mul_sum]
  split
  · have := energy_nn u
    exact (full_bound u k).trans (le_add_of_nonneg_right (by unfold bill slopeSize; positivity))
  · apply (pow_le_pow_left₀ (norm_nonneg _) (mixed_mode S u k) 2).trans
    rw [mul_pow,zero_add,show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (part_bound u k _) (by norm_num)

private theorem young (a : ℝ) (x y : CVec) :
    a^2 * (inner ℂ x y).re ≤ a^2 * a^2 * ‖x‖^2 / 2 + ‖y‖^2 := by
  have h := (Complex.re_le_norm (inner ℂ x y)).trans (norm_inner_le_norm ..)
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans
  nlinarith [sq_nonneg (a^2 * ‖x‖ - ‖y‖), sq_nonneg ‖y‖]

/-- A single estimate for every choice of deleted rows, even if
the choice depends on the state. All three slots of the cubic change. -/
theorem mixed_bound (S : Rows) (u : State) :
    production u ≤ production (omitRows S u) + loss u / 2 +
      20 * S.keys.card * energy u * slopeSize u := by
  have hw : ∀ k : Lattice, 0 ≤ length k ^ 2 ∧ length k ^ 2 ≤ length k ^ 2 :=
    fun _ => ⟨sq_nonneg _, le_rfl⟩
  have tot : HasSum (fun k => ∑ p ∈ S.keys, charge u p k)
      (20 * S.keys.card * energy u * slopeSize u) := by
    have h := hasSum_sum (s := S.keys) (fun p _ => charge_sum u p)
    rw [sum_const,nsmul_eq_mul] at h
    rw [show 20 * S.keys.card * energy u * slopeSize u =
      (S.keys.card:ℝ) * (20 * energy u * slopeSize u) by ring]
    exact h
  rw [← tot.tsum_eq]
  unfold production loss transfer dissipation
  rw [← tsum_div_const, ← (transfer_summable hw (omitRows S u)).tsum_add
    ((dissipation_summable hw u).div_const 2), ← Summable.tsum_add
    ((transfer_summable hw (omitRows S u)).add ((dissipation_summable hw u).div_const 2))
    tot.summable]
  apply (transfer_summable hw u).tsum_le_tsum _
    (((transfer_summable hw (omitRows S u)).add ((dissipation_summable hw u).div_const 2)).add
      tot.summable)
  intro k
  apply le_trans _ (add_le_add le_rfl (forcing S u k))
  rw [omitRows_apply]
  split
  · simpa using young (length k) (u.val k) (bilinear u.val u.val k)
  · have h := young (length k) (u.val k)
      (bilinear u.val u.val k - bilinear (omitRows S u).val (omitRows S u).val k)
    rw [inner_sub_right, Complex.sub_re] at h
    linarith

end
end APulso.Brocot
