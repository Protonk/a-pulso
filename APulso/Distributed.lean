import APulso.Receipt
import APulso.RowGain

/-! How much of the response to removing one receiving pair can a
second row record? Sum over possible recipients at a fixed state. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Finset
open scoped InnerProductSpace
noncomputable section

theorem gain_bound (u : State) (k : Lattice) :
    length k ^ 2 * gain u k ≤ energy u * slopeSize u := by
  have h := (Complex.re_le_norm (inner ℂ (u.val k) (bilinear u.val u.val k))).trans
    (norm_inner_le_norm ..)
  unfold gain rowWork
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (length k)), full_bound u k,
    sq_nonneg (2 * length k ^ 2 * ‖u.val k‖ - ‖bilinear u.val u.val k‖)]

private def inputCost (u : State) (q p : Lattice) : ℝ :=
  profile 1 u.val p ^ 2 + bill u (p-q)

private theorem inputCost_sum (u : State) (q : Lattice) :
    HasSum (inputCost u q) ((1 + 4 * energy u) * slopeSize u) := by
  have h : HasSum (fun p => bill u (p-q)) (4 * energy u * slopeSize u) :=
    (Equiv.subRight q).hasSum_iff.mpr (bill_sum u)
  rw [add_mul,one_mul]
  exact (squares u 1 (by decide)).add h

private theorem one_input (u : State) (q p : Lattice) :
    length p ^ 2 * (‖u.val q‖ * (2 * (‖u.val p‖ * ‖u.val (q-p)‖))) ≤ inputCost u q p := by
  have flip : ‖u.val (q-p)‖ = ‖u.val (p-q)‖ := by
    rw [← neg_sub p q,u.property.1.2.1]
    simp [conjVec,EuclideanSpace.norm_eq]
  have h := part_bound u p {q}
  simp only [sum_singleton] at h
  rw [flip]
  unfold inputCost
  rw [profile,pow_one]
  nlinarith only [h,sq_nonneg (length p * ‖u.val p‖ -
    length p * (‖u.val q‖ * ‖u.val (p-q)‖))]

private def responseCost (u : State) (q k : Lattice) :=
  length q * (inputCost u q k + inputCost u q (-k))

private theorem responseCost_sum (u : State) (q : Lattice) :
    HasSum (responseCost u q) (length q * ((2 + 8 * energy u) * slopeSize u)) := by
  have h : HasSum (fun k => inputCost u q (-k)) ((1 + 4 * energy u) * slopeSize u) :=
    (Equiv.neg Lattice).hasSum_iff.mpr (inputCost_sum u q)
  rw [show (2 + 8 * energy u) * slopeSize u = (1 + 4 * energy u) * slopeSize u +
    (1 + 4 * energy u) * slopeSize u by ring]
  exact ((inputCost_sum u q).add h).mul_left _

private theorem responseCost_nn (u : State) (q k : Lattice) : 0 ≤ responseCost u q k := by
  have := energy_nn u
  have : 0 ≤ length q := norm_nonneg _
  unfold responseCost inputCost bill slopeSize
  positivity

private theorem pair_change (u : State) (k q : Lattice) (P : Rows)
    (hp : P.keys = {k,-k}) (survives : q ∉ P.keys) :
    length k ^ 2 * |rowWork (omitRows P u) q - rowWork u q| ≤ responseCost u q k := by
  let v := omitRows P u
  let f := fun p => ‖u.val p‖ * ‖u.val (q-p)‖
  have hsum : (∑ p ∈ P.keys, f p) ≤ f k + f (-k) := by
    rw [hp]
    by_cases h : k = -k
    · rw [← h, pair_eq_singleton, sum_singleton]
      exact le_add_of_nonneg_right (by unfold f; positivity)
    · exact (sum_pair h).le
  have h : |rowWork v q - rowWork u q| ≤
      ‖u.val q‖ * (2 * (length q * (f k + f (-k)))) := by
    unfold rowWork v
    rw [omitRows_apply, if_neg survives, abs_sub_comm, ← Complex.sub_re, ← inner_sub_right]
    apply (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans _)
    exact mul_le_mul_of_nonneg_left ((mixed_mode P u q).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)) (by norm_num))) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  have h' := one_input u q (-k)
  rw [MildState.length_neg] at h'
  unfold responseCost
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (one_input u q k) h') (norm_nonneg _))
  unfold f length
  exact le_of_eq (by ring)

private theorem outside_large (u : State) (S : Finset Lattice) (L : ℝ) (hL : 0 ≤ L)
    (rise : S.card * (energy u * slopeSize u) +
      L * ((∑ q ∈ S, length q) * ((2 + 8 * energy u) * slopeSize u)) <
        production u - loss u) :
    ∃ k ∉ S, L * (∑ q ∈ S, responseCost u q k) < length k ^ 2 * gain u k := by
  have first : HasSum (fun k => if k ∈ S then energy u * slopeSize u else 0)
      (S.card * (energy u * slopeSize u)) := by
    have h := hasSum_sum (s := S) (fun k _ => hasSum_ite_eq k (energy u * slopeSize u))
    simpa only [sum_ite_eq, sum_const,nsmul_eq_mul] using h
  have second := hasSum_sum (s := S) (fun q _ => responseCost_sum u q)
  rw [← sum_mul] at second
  by_contra! no
  apply (not_le_of_gt rise)
  apply hasSum_le _ (gain_sum u) (first.add (second.mul_left L))
  intro k
  split
  · exact (gain_bound _ _).trans (le_add_of_nonneg_right
      (mul_nonneg hL (sum_nonneg fun q _ => responseCost_nn u q k)))
  · rw [zero_add]
    exact no k ‹_›

private theorem response_le (u : State) (q k : Lattice) :
    length k ^ 2 * |outsideReceipt (Rows.pair k) u q| ≤ responseCost u q k := by
  unfold outsideReceipt
  split
  · rw [abs_zero, mul_zero]
    exact responseCost_nn _ _ _
  · exact pair_change u k q _ rfl ‹_›

/-- Fix an output row q and sum its absolute responses over all possible
single-pair removals. Each response is weighted at the removed frequency. -/
theorem response_budget (u : State) (q : Lattice) :
    Summable (fun k => length k ^ 2 * |outsideReceipt (Rows.pair k) u q|) ∧
      ∑' k, length k ^ 2 * |outsideReceipt (Rows.pair k) u q| ≤
        length q * ((2 + 8 * energy u) * slopeSize u) := by
  have h := responseCost_sum u q
  have le := response_le u q
  have s := Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    le h.summable
  exact ⟨s,(s.tsum_le_tsum le h.summable).trans h.tsum_eq.le⟩

/-- No prescribed list within this budget captures the response of
every growing row. The time derivative is that of the original state. -/
theorem distributed (u : State) (S : Finset Lattice) (L : ℝ) (hL : 0 ≤ L)
    (rise : S.card * (energy u * slopeSize u) +
      L * ((∑ q ∈ S, length q) * ((2 + 8 * energy u) * slopeSize u)) <
        production u - loss u) :
    ∃ k ∉ S, 0 < gain u k ∧ L * (∑ q ∈ S, |outsideReceipt (Rows.pair k) u q|) < gain u k := by
  obtain ⟨k,hk,lt⟩ := outside_large u S L hL rise
  have h : L * (∑ q ∈ S, |outsideReceipt (Rows.pair k) u q|) < gain u k := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (length k))
    rw [mul_left_comm, mul_sum]
    apply lt_of_le_of_lt _ lt
    apply mul_le_mul_of_nonneg_left _ hL
    exact sum_le_sum fun q _ => response_le _ _ _
  exact ⟨k,hk,lt_of_le_of_lt (by positivity) h,h⟩

end
end APulso.Brocot
