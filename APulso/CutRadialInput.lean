import APulso.CutRadius

/-! A destination beyond twice the radius requires an input at or
above the radius. If the derivative hits the shorter input, move
its squared frequency to the other input before summing. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot Finset
noncomputable section

private def above (v : State) (n : ℕ) (p : Lattice) :=
  if (n : ℝ) ≤ length p then profile 1 v.val p ^ 2 else 0

private theorem above_nn (v : State) (n : ℕ) (p : Lattice) : 0 ≤ above v n p := by
  unfold above
  split <;> positivity

private theorem above_sum (v : State) (n : ℕ) : HasSum (above v n) (hot v n) := by
  have head : HasSum (fun p => if p ∈ ball n then profile 1 v.val p ^ 2 else 0)
      (∑ p ∈ ball n, profile 1 v.val p ^ 2) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := ball n)
      (fun p _ => hasSum_ite_eq p (profile 1 v.val p ^ 2))
  refine ((squares v 1 (by decide)).sub head).congr_fun fun p => ?_
  simp only [above, mem_ball]
  split <;> rename_i h
  · rw [if_neg (not_lt.mpr h), sub_zero]
  · rw [if_pos (not_le.mp h), sub_self]

theorem hot_boundary (v : State) (n : ℕ) (G : Finset Lattice)
    (far : ∀ q ∈ G, (n : ℝ) ≤ length q) :
    (∑ q ∈ G, profile 1 v.val q ^ 2) ≤ hot v n := by
  have a := above_sum v n
  refine le_trans ?_ ((a.summable.sum_le_tsum G (fun _ _ => above_nn ..)).trans_eq a.tsum_eq)
  exact le_of_eq (sum_congr rfl fun q hq => (if_pos (far q hq)).symm)

private theorem switch (v : State) (n : ℕ) (q p : Lattice) (far : (2:ℝ)*n ≤ length q) :
    profile 1 v.val p ^ 2 * ‖v.val (q-p)‖ ^ 2 ≤
      above v n p * ‖v.val (q-p)‖ ^ 2 + above v n (q-p) * ‖v.val p‖ ^ 2 := by
  by_cases hp : (n : ℝ) ≤ length p
  · rw [show above v n p = _ from if_pos hp]
    exact le_add_of_nonneg_right (mul_nonneg (above_nn ..) (sq_nonneg _))
  have vec : vector q = vector p + vector (q-p) := by
    ext i
    fin_cases i <;> simp [vector]
  have tri : length q ≤ length p + length (q-p) := by
    unfold length
    rw [vec]
    exact norm_add_le _ _
  have h : (n : ℝ) ≤ length (q-p) := by linarith only [hp, far, tri]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (above_nn ..) (sq_nonneg _)))
  rw [above, if_pos h, profile, profile, pow_one, pow_one, mul_pow, mul_pow,
    mul_right_comm _ (‖v.val (q-p)‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ((not_le.mp hp).le.trans h) 2) (sq_nonneg _)) (sq_nonneg _)

/-- Sum every ordered input to the selected outputs. Both possible
locations of the high input use the same tail of the squared slope. -/
theorem input_tail (v : State) (n : ℕ) (G : Finset Lattice)
    (far : ∀ q ∈ G, (2:ℝ)*n ≤ length q) :
    (∑ q ∈ G, inputSquares v q) ≤ 2 * energy v * hot v n := by
  let f (q p : Lattice) := above v n p * ‖v.val (q-p)‖ ^ 2
  have all : HasSum (fun z : Lattice × Lattice => f z.1 z.2) (energy v * hot v n) := by
    have x := LineSupply.energy_sum v
    have y := above_sum v n
    rw [mul_comm, ← x.tsum_eq, ← y.tsum_eq,
      tsum_mul_tsum_of_summable_norm y.summable.norm x.summable.norm]
    exact TorusSeries.routes.hasSum_iff.mpr
      (summable_mul_of_summable_norm y.summable.norm x.summable.norm).hasSum
  let cost (q : Lattice) := ∑' p, f q p
  have each (q) : HasSum (f q) (cost q) := (all.summable.prod_factor q).hasSum
  have total : HasSum cost (energy v * hot v n) := all.prod_fiberwise each
  have nn (q) : 0 ≤ cost q := tsum_nonneg fun _ => mul_nonneg (above_nn ..) (sq_nonneg _)
  have bound := (total.summable.sum_le_tsum G (fun q _ => nn q)).trans_eq total.tsum_eq
  rw [mul_assoc, two_mul]
  apply le_trans _ (add_le_add bound bound)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  refine hasSum_le ?_ ((input_pairs_sum v).summable.prod_factor q).hasSum
    ((each q).add ((Equiv.subLeft q).hasSum_iff.mpr (each q)))
  intro p
  simpa only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel, f] using
    switch v n q p (far q hq)

end
end APulso.CutFlow
