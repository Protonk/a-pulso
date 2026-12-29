import APulso.SupplyConvolution

/-! Dualize the half-derivative estimate (47) using a finite set of
output rows. The test can be chosen after seeing the input arrays. -/

namespace APulso.RelayDual
open Toromi Toromi.Sobolev Toromi.PeriodicStability Finset Filter
noncomputable section

variable {a b c : Lattice → ℝ} {A B : ℝ}

/-- Apply (47) to c and the reflection of a, restricting both sums. -/
private theorem reflected (za : a 0 = 0) (zc : c 0 = 0)
    (ha : HasSum (fun p => (length p * a p) ^ 2) A) (F S : Finset Lattice) :
    (∑ q ∈ S, length q * (∑ k ∈ F, c k * a (k-q)) ^ 2) ≤
      312 * A * ∑ k ∈ F, (length k * c k) ^ 2 := by
  let f (k q : Lattice) := (length k * c k) ^ 2 * (length (k-q) * a (k-q)) ^ 2
  have each (q) : length q * (∑ k ∈ F, c k * a (k-q)) ^ 2 ≤ 312 * ∑ k ∈ F, f k q := by
    by_cases hq : q = 0
    · rw [hq, show length 0 = 0 by simp [length, vector], zero_mul]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have pos := zero_lt_one.trans_le (frequency_gap hq)
    have h := SupplyConvolution.row (b := fun p => a (-p)) zc (by simpa using za) hq F
    simp only [neg_sub, show ∀ k : Lattice, length (q-k) = length (k-q) from
      fun k => by rw [← neg_sub k q, MildState.length_neg]] at h
    exact (mul_le_mul_of_nonneg_left h pos.le).trans_eq (by unfold f; field_simp)
  have right (k) : (∑ q ∈ S, f k q) ≤ (length k * c k) ^ 2 * A := by
    have h : HasSum (fun q => (length (k-q) * a (k-q)) ^ 2) A :=
      (Equiv.subLeft k).hasSum_iff.mpr ha
    unfold f
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((h.summable.sum_le_tsum S fun _ _ => sq_nonneg _).trans_eq h.tsum_eq) (sq_nonneg _)
  refine (sum_le_sum (s := S) (fun q _ => each q)).trans ?_
  rw [← mul_sum, sum_comm]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum (s := F) (fun k _ => right k))
    (by norm_num : (0 : ℝ) ≤ 312)).trans_eq (by rw [← sum_mul]; ring)

/-- A common truncation on the input with negative regularity lets
us reverse the two sums without any prior summability of their product. -/
theorem test (za : a 0 = 0) (zb : b 0 = 0) (zc : c 0 = 0)
    (ha : HasSum (fun p => (length p * a p) ^ 2) A)
    (hb : HasSum (fun q => b q ^ 2 / length q) B) (F S : Finset Lattice) :
    (∑ k ∈ F, c k * ∑ q ∈ S, a (k-q) * b q) ^ 2 ≤
      312 * (A * B) * ∑ k ∈ F, (length k * c k) ^ 2 := by
  let g q := ∑ k ∈ F, c k * a (k-q)
  have eq : (∑ k ∈ F, c k * ∑ q ∈ S, a (k-q) * b q) = ∑ q ∈ S, g q * b q := by
    simp only [g, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  rw [eq]
  have nn (q) : 0 ≤ b q ^ 2 / length q := div_nonneg (sq_nonneg _) (norm_nonneg _)
  have gn (q) : 0 ≤ length q * g q ^ 2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have cs : (∑ q ∈ S, g q * b q) ^ 2 ≤
      (∑ q ∈ S, b q ^ 2 / length q) * ∑ q ∈ S, length q * g q ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun q _ => nn q) (fun q _ => gn q)
    intro q _
    by_cases h : q = 0
    · simp [h, zb]
    have pos := zero_lt_one.trans_le (frequency_gap h)
    exact le_of_eq (by field_simp)
  have small := (hb.summable.sum_le_tsum S (fun q _ => nn q)).trans_eq hb.tsum_eq
  exact cs.trans ((mul_le_mul small (reflected za zc ha F S) (sum_nonneg fun q _ => gn q)
    ((sum_nonneg fun q _ => nn q).trans small)).trans_eq (by ring))

/-- Test against the truncated convolution divided by the output heat rate. -/
theorem projection (za : a 0 = 0) (zb : b 0 = 0)
    (ha : HasSum (fun p => (length p * a p) ^ 2) A)
    (hb : HasSum (fun q => b q ^ 2 / length q) B) (F S : Finset Lattice) :
    (∑ k ∈ F, (∑ q ∈ S, a (k-q) * b q) ^ 2 / length k ^ 2) ≤ 312 * (A * B) := by
  let f k := ∑ q ∈ S, a (k-q) * b q
  let c k := f k / length k ^ 2
  have zc : c 0 = 0 := by simp [c, length, vector]
  have pairing (k) : c k * f k = f k ^ 2 / length k ^ 2 := by
    unfold c
    ring
  have norm (k) : (length k * c k) ^ 2 = f k ^ 2 / length k ^ 2 := by
    unfold c
    by_cases h : length k = 0
    · simp [h]
    field_simp
  have h := test za zb zc ha hb F S
  change (∑ k ∈ F, c k * f k) ^ 2 ≤ _ at h
  simp_rw [pairing, norm] at h
  have nn : 0 ≤ 312 * (A * B) := mul_nonneg (by norm_num) (mul_nonneg
    (ha.tsum_eq ▸ tsum_nonneg fun _ => sq_nonneg _)
    (hb.tsum_eq ▸ tsum_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)))
  by_contra! lt
  exact (mul_lt_mul_of_pos_right lt (nn.trans_lt lt)).not_ge (by simpa only [sq] using h)

/-- Each convolution sum converges absolutely, including the row at zero. -/
theorem converges (za : a 0 = 0) (zb : b 0 = 0)
    (ha : Summable (fun p => (length p * a p) ^ 2))
    (hb : Summable (fun q => b q ^ 2 / length q)) (k : Lattice) :
    Summable (fun q => a (k-q) * b q) := by
  have rev : Summable (fun q => (length (k-q) * a (k-q)) ^ 2) :=
    (Equiv.subLeft k).summable_iff.mpr ha
  apply Summable.of_norm_bounded ((rev.mul_left (length k + 1)).add hb)
  intro q
  change ‖a (k-q) * b q‖ ≤ (length k + 1) * (length (k-q) * a (k-q)) ^ 2 +
    b q ^ 2 / length q
  have nk : 0 ≤ length k := norm_nonneg _
  by_cases z : q = 0
  · rw [z, zb, mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    positivity
  have pos := zero_lt_one.trans_le (frequency_gap z)
  have cs : ‖a (k-q) * b q‖ ≤ length q * a (k-q) ^ 2 + b q ^ 2 / length q := by
    rw [Real.norm_eq_abs, abs_mul, ← sub_le_iff_le_add', le_div_iff₀ pos]
    have sq := sq_nonneg (length q * |a (k-q)| - |b q|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at sq
    nlinarith [sq_nonneg (length q * a (k-q)), sq_nonneg (b q)]
  refine cs.trans (add_le_add ?_ le_rfl)
  by_cases p : k-q = 0
  · simp [p, za]
  have gap := frequency_gap p
  have vec : vector q = vector k - vector (k-q) := by
    ext i
    fin_cases i <;> simp [vector]
  have tri : length q ≤ length k + length (k-q) := by
    unfold length
    rw [vec]
    exact norm_sub_le _ _
  rw [mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_nonneg nk (sub_nonneg.mpr (one_le_pow₀ gap (n := 2)))]

/-- Dual of (47). The homogeneous output norm ignores the value at zero.
Both inputs must still vanish there. -/
theorem bound (za : a 0 = 0) (zb : b 0 = 0)
    (ha : HasSum (fun p => (length p * a p) ^ 2) A)
    (hb : HasSum (fun q => b q ^ 2 / length q) B) :
    Summable (fun k => (∑' p, a p * b (k-p)) ^ 2 / length k ^ 2) ∧
      (∑' k, (∑' p, a p * b (k-p)) ^ 2 / length k ^ 2) ≤ 312 * (A * B) := by
  have lim (k : Lattice) :
      Tendsto (fun S : Finset Lattice => (∑ q ∈ S, a (k-q) * b q) ^ 2 / length k ^ 2)
        atTop (nhds ((∑' p, a p * b (k-p)) ^ 2 / length k ^ 2)) := by
    rw [← (Equiv.subLeft k).tsum_eq (fun p => a p * b (k-p))]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    exact ((converges za zb ha.summable hb.summable k).hasSum.pow 2).div_const _
  have partialBound (F : Finset Lattice) :
      (∑ k ∈ F, (∑' p, a p * b (k-p)) ^ 2 / length k ^ 2) ≤ 312 * (A * B) :=
    le_of_tendsto (tendsto_finsetSum F fun k _ => lim k)
      (Eventually.of_forall (projection za zb ha hb F))
  have nn (k : Lattice) : 0 ≤ (∑' p, a p * b (k-p)) ^ 2 / length k ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨summable_of_sum_le nn partialBound, Real.tsum_le_of_sum_le nn partialBound⟩

end
end APulso.RelayDual
