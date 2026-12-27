import APulso.PresenceList
import APulso.PresenceEnvelope
import APulso.Distributed

/-! Which pairs help a growing row by being present? Compare today's
coefficients with a fixed state v before choosing any lists. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset Filter
noncomputable section

def coveredPresence (u v : State) (q : Lattice) (R : ℝ) (A : Finset Lattice) (k : Lattice) :=
  if k ∈ A ∨ ‖u.val k‖ ≤ R * ‖v.val k‖ then |effect u k u.val q| else 0

theorem coveredPresence_sum (u v : State) (q : Lattice) (R : ℝ) (A : Finset Lattice) :
    Summable (coveredPresence u v q R A) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (presence_sum u q).summable.abs <;>
    intro k <;> unfold coveredPresence <;> split <;> simp

theorem coveredPresence_bound (u v : State) (q : Lattice) {R : ℝ} (hR : 0 ≤ R)
    {A : Finset Lattice} {N : ℕ} (size : A.card ≤ N) :
    (∑' k, coveredPresence u v q R A k) ≤
      4 * ‖u.val q‖ * (Real.sqrt (N * inputSquares u q) + R * Real.sqrt (presenceCost u v q)) := by
  apply Real.tsum_le_of_sum_le (fun k => by unfold coveredPresence; split <;> positivity)
  intro S
  let B := (S \ A).filter fun k => ‖u.val k‖ ≤ R * ‖v.val k‖
  have le : (∑ k ∈ S, coveredPresence u v q R A k) ≤
      (∑ k ∈ A, |effect u k u.val q|) + ∑ k ∈ B, |effect u k u.val q| := by
    rw [← sum_inter_add_sum_sdiff S A]
    apply add_le_add
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S ∩ A ⊆ A from inter_subset_right)
        (fun k _ _ => abs_nonneg _))
      exact sum_le_sum (fun k _ => by unfold coveredPresence; split <;> simp)
    · unfold B
      rw [sum_filter]
      exact sum_le_sum fun k hk => by simp [coveredPresence,(mem_sdiff.mp hk).2]
  apply le.trans
  rw [mul_add,← mul_assoc _ R]
  exact add_le_add (presence_list u q size)
    (presence_envelope u v q hR B (fun _ h => (mem_filter.mp h).2))

/-- A row whose gain exceeds both the list and the envelope costs. -/
def Supplied (u v : State) (q : Lattice) (N : ℕ) (M L : ℝ) : Prop :=
  4 * L ^ 2 * N * (inputSquares u q + M ^ 2 * presenceCost u v q) < length q ^ 2 * gain u q

namespace Supplied
variable {u v : State} {q : Lattice} {N : ℕ} {M L : ℝ} (h : Supplied u v q N M L)
include h

theorem spread : Spread u q N L := by
  have := presenceCost_nn u v q
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)) h

theorem small (hM : 0 ≤ M) (hL : 1 ≤ L) (A : Finset Lattice) (size : A.card ≤ N) :
    L * (∑' k, coveredPresence u v q (M * Real.sqrt N) A k) < 4 * rowWork u q := by
  let a := Real.sqrt (N * inputSquares u q)
  let b := M * Real.sqrt N * Real.sqrt (presenceCost u v q)
  have ci := inputSquares_nn u q
  have cz := presenceCost_nn u v q
  have ha : a ^ 2 = N * inputSquares u q := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = M ^ 2 * N * presenceCost u v q := by
    unfold b
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ)),Real.sq_sqrt cz]
  have hl : 0 ≤ L := by linarith
  have sq : (L * (a+b)) ^ 2 ≤ 4 * L ^ 2 * N * (inputSquares u q + M ^ 2 * presenceCost u v q) := by
    rw [mul_pow]
    calc
      _ ≤ L ^ 2 * (4 * (a ^ 2 + b ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg (a-b)]
      _ = _ := by rw [ha,hb]; ring
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (coveredPresence_bound u v q (by positivity : 0 ≤ M * Real.sqrt N) size) hl)
  by_contra! small
  have un : ‖u.val q‖ * (L * (a+b)) ≥ rowWork u q := by
    change 4 * rowWork u q ≤ L * (4 * ‖u.val q‖ * (a+b)) at small
    linarith
  have le := mul_le_mul_of_nonneg_left un (sq_nonneg (length q))
  have lt := sq.trans_lt h
  unfold gain at lt
  linarith only [le,lt,sq_nonneg (length q ^ 2 * ‖u.val q‖ - L * (a+b)),
    sq_nonneg (length q ^ 2 * ‖u.val q‖),sq_nonneg (L * (a+b))]

theorem helper (hM : 0 ≤ M) (hL : 1 ≤ L) (A : Finset Lattice) (size : A.card ≤ N) :
    ∃ k ∉ A, M * Real.sqrt N * ‖v.val k‖ < ‖u.val k‖ ∧ 0 < effect u k u.val q := by
  have cap := h.small hM hL A size
  have nn : 0 ≤ ∑' k, coveredPresence u v q (M * Real.sqrt N) A k :=
    tsum_nonneg fun _ => by unfold coveredPresence; split <;> positivity
  by_contra! none
  apply (not_le_of_gt ((le_mul_of_one_le_left nn hL).trans_lt cap))
  apply hasSum_le _ (presence_sum u q) (coveredPresence_sum u v q _ A).hasSum
  intro k
  unfold coveredPresence
  split
  · exact le_abs_self _
  · rename_i ne
    exact none k (not_or.mp ne).1 (lt_of_not_ge (not_or.mp ne).2)

end Supplied

theorem supplied_outside (u v : State) (M L : ℝ) {N : ℕ}
    (rise : (energy u + 4 * L ^ 2 * (energy u + M ^ 2 * plusOne v.val ^ 2)) *
      N * slopeSize u < production u - loss u)
    (F : Finset Lattice) (size : F.card ≤ N) :
    ∃ q ∉ F, Supplied u v q N M L := by
  have first : HasSum (fun q => if q ∈ F then energy u * slopeSize u else 0)
      (F.card * (energy u * slopeSize u)) := by
    have h := hasSum_sum (s := F) (fun k _ => hasSum_ite_eq k (energy u * slopeSize u))
    simpa only [sum_ite_eq,sum_const,nsmul_eq_mul] using h
  have second := ((inputSquares_sum u).add
    ((presenceCost_sum u v).mul_left (M ^ 2))).mul_left (4 * L ^ 2 * N)
  have := energy_nn u
  have y : 0 ≤ slopeSize u := sq_nonneg _
  by_contra! no
  have le := hasSum_le (by
    intro q
    have c := inputSquares_nn u q
    have z := presenceCost_nn u v q
    split
    · exact (gain_bound u q).trans (le_add_of_nonneg_right (by positivity))
    · rw [zero_add]
      exact le_of_not_gt (no q ‹_›)) (gain_sum u) (first.add second)
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (F.card:ℝ) ≤ N)
    (show 0 ≤ energy u * slopeSize u by positivity)
  linarith only [le,a,rise]

end
end APulso.Brocot
