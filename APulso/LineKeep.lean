import APulso.LineBoth

/-! Removing arbitrarily chosen input lines from every selected
output leaves almost all of its signed nonlinear work. -/

namespace APulso.LineWork
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot LineScale
open scoped Classical InnerProductSpace
noncomputable section

variable {A C σ : ℝ} {p : Lattice} {F : Finset Lattice} {v : State}

/-- The absolute sum can pay even for a partial deletion on each line. -/
theorem removed (v : State) (hp : p ≠ 0) (D : Set Lattice) (R : Finset Lattice)
    (size : (R.card:ℝ) ≤ C * length p ^ 2)
    (cover : ∀ q ∈ D, ∃ a ∈ R, LineCover.Same p q a) :
    |2 * inner ℝ (v.val p) (SupplyLabels.total v p D)| ≤ allowance v C p := by
  have bound := SupplyLabels.label_cost v hp D R cover
  have dominated := ((incoming_sum v p).summable.indicator D).hasSum.norm_le_of_bounded
    (ReturnQuota.series v p D).hasSum (fun q => by by_cases e : q ∈ D <;> simp [e])
  have cost : ‖SupplyLabels.total v p D‖ ^ 2 ≤ length p ^ 2 * (16*C * inputSquares v p) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) dominated 2).trans (bound.trans ?_)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size
      (by norm_num : (0:ℝ) ≤ 16)) (inputSquares_nn v p)).trans_eq (by ring)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le (frequency_gap hp)) 2)
  simp only [allowance,profile,pow_one]
  linarith only [cost, sq_nonneg (length p ^ 2 * ‖v.val p‖ - ‖SupplyLabels.total v p D‖)]

theorem Side.positive (side : Side v A C σ F) (ha : 0 ≤ A) (hc : 0 ≤ C) (hp : p ∈ F) :
    0 < σ * work v p := (mul_nonneg ha (allowance_nn v hc p)).trans_lt (side.each p hp)

theorem Side.occupied (side : Side v A C σ F) (ha : 0 ≤ A) (hc : 0 ≤ C) (hp : p ∈ F) :
    v.val p ≠ 0 := by
  have pos := side.positive ha hc hp
  intro zero
  simp [work,zero] at pos

/-- The sign is fixed by the side, and every deletion is tested
against the original coefficient of that same row. -/
theorem Side.survives (side : Side v A C σ F) (ha : 0 < A) (hc : 0 ≤ C)
    (hs : |σ| ≤ 1) (hp : p ∈ F) (D : Set Lattice) (R : Finset Lattice)
    (size : (R.card:ℝ) ≤ C * length p ^ 2)
    (cover : ∀ q ∈ D, ∃ a ∈ R, LineCover.Same p q a) :
    (1 - 1/A) * (σ * work v p) <
      σ * (2 * inner ℝ (v.val p) (bilinear v.val v.val p - SupplyLabels.total v p D)) := by
  have nz : p ≠ 0 := fun e => side.occupied ha.le hc hp (e ▸ v.property.1.1)
  let y := 2 * inner ℝ (v.val p) (SupplyLabels.total v p D)
  have comp : σ * y ≤ allowance v C p := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (removed v nz D R size cover)
  have small : σ * y < σ * work v p / A :=
    (lt_div_iff₀' ha).mpr ((mul_le_mul_of_nonneg_left comp ha.le).trans_lt (side.each p hp))
  rw [inner_sub_right,mul_sub,mul_sub,sub_mul,one_mul,one_div,inv_mul_eq_div]
  exact sub_lt_sub_left small _

/-- The two signs need not choose the same band. -/
theorem Side.many (side : Side v A C σ F) {k : Lattice} (hk : k ≠ 0)
    {L m : ℝ} (hm : 0 ≤ m) (le : 5*L + LineCover.cost k m ≤ C) :
    ∃ n, LineCrowd.Many k L m F n := by
  apply LineCrowd.find hk hm
  intro thin
  exact side.broad fun n => (thin n).trans (mul_le_mul_of_nonneg_right le (by positivity))

end
end APulso.LineWork
