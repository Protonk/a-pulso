import APulso.LineHigh

/-! A row in the nth shell requires at least one input at or above
half its lower radius. Estimate the whole convolution using this one
tail, shared by every output of the shell. -/

namespace APulso.LineSupply
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Finset
noncomputable section

private theorem partner {p q : Lattice} {R : ℝ} (lo : R ≤ length p) (hq : ¬R ≤ 2 * length q) :
    R ≤ 2 * length (p-q) := by
  have vec : vector p = vector q + vector (p-q) := by
    ext i
    fin_cases i <;> simp [vector]
  have tri : length p ≤ length q + length (p-q) := by
    unfold length
    rw [vec]
    exact norm_add_le _ _
  linarith only [lo, hq, tri]

private theorem convolution (n : ℕ) (v : State) (p : Lattice) (lo : (2:ℝ)^n ≤ length p) :
    (∑' q, ‖v.val q‖ * ‖v.val (p-q)‖) ≤
      Real.sqrt ((energy v + energy v) * (high n v + high n v)) := by
  let x (q : Lattice) := ‖v.val q‖ ^ 2
  let y (q : Lattice) := if (2:ℝ)^n ≤ 2 * length q then x q else 0
  have xn (q) : 0 ≤ x q := sq_nonneg _
  have yn (q) : 0 ≤ y q := by unfold y; split <;> simp [xn]
  have sx : HasSum (fun q => x q + x (p-q)) (energy v + energy v) :=
    (energy_sum v).add ((Equiv.subLeft p).hasSum_iff.mpr (energy_sum v))
  have sy : HasSum (fun q => y q + y (p-q)) (high n v + high n v) :=
    (high_sum n v).add ((Equiv.subLeft p).hasSum_iff.mpr (high_sum n v))
  apply Real.tsum_le_of_sum_le (fun _ => by positivity)
  intro F
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul
    ((sx.summable.sum_le_tsum F (fun q _ => add_nonneg (xn _) (xn _))).trans_eq sx.tsum_eq)
    ((sy.summable.sum_le_tsum F (fun q _ => add_nonneg (yn _) (yn _))).trans_eq sy.tsum_eq)
    (sum_nonneg fun q _ => add_nonneg (yn _) (yn _)) (add_nonneg (energy_nn _) (energy_nn _)))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => add_nonneg (xn _) (xn _)
  · exact fun _ _ => add_nonneg (yn _) (yn _)
  intro q _
  rw [mul_pow]
  by_cases hq : (2:ℝ)^n ≤ 2 * length q
  · rw [mul_comm]
    have h : y q = x q := if_pos hq
    exact mul_le_mul (le_add_of_nonneg_left (xn _))
      (h.symm.le.trans (le_add_of_nonneg_right (yn _))) (xn _) (add_nonneg (xn _) (xn _))
  have h : y (p-q) = x (p-q) := if_pos (partner lo hq)
  exact mul_le_mul (le_add_of_nonneg_right (xn _))
    (h.symm.le.trans (le_add_of_nonneg_left (yn _))) (xn _) (add_nonneg (xn _) (xn _))

theorem nonlinear (n : ℕ) (v : State) (p : Lattice) (lo : (2:ℝ)^n ≤ length p)
    (hi : length p < 2*(2:ℝ)^n) :
    ‖bilinear v.val v.val p‖ ^ 2 ≤ 16 * (2:ℝ)^(2*n) * energy v * high n v := by
  have h := lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  have coef := (LocalH3.pointwise h h v.property.1.2.2 p).trans
    (mul_le_mul hi.le (convolution n v p lo) (tsum_nonneg fun _ => by positivity) (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _) coef 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (add_nonneg (energy_nn _) (energy_nn _))
    (add_nonneg (high_nn _ _) (high_nn _ _))), Nat.mul_comm 2 n, pow_mul]
  ring

end
end APulso.LineSupply
