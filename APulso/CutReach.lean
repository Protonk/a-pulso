import APulso.CutFlow

/-! Count the arriving transfers using the length of the destination.
The list of sources can be chosen independently for each destination. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot Finset
open scoped InnerProductSpace
noncomputable section

variable {b M : ℝ} {v : State}

theorem at_target (v : State) (q : Lattice) (F : Finset Lattice)
    (size : Real.sqrt F.card ≤ b * length q) :
    (∑ p ∈ F, |edge v p q|) ≤
      2*b * (profile 1 v.val q * Real.sqrt (inputSquares v q)) := by
  have a : (∑ p ∈ F, ‖incoming v q p‖) ≤ Real.sqrt F.card * Real.sqrt (inputSquares v q) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (incoming_list v q F)
  have point (p : Lattice) : |edge v p q| ≤ 2 * ‖v.val q‖ * ‖incoming v q p‖ := by
    rw [edge,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by norm_num)
  refine (sum_le_sum (fun p _ => point p)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right size
    (Real.sqrt_nonneg _))) (by positivity : 0 ≤ 2 * ‖v.val q‖)).trans_eq ?_
  simp only [profile,pow_one]
  ring

theorem reach (hb : 0 ≤ b) (en : energy v ≤ M)
    (G : Finset Lattice) (sources : Lattice → Finset Lattice)
    (size : ∀ q ∈ G, Real.sqrt (sources q).card ≤ b * length q) :
    (∑ q ∈ G, ∑ p ∈ sources q, |edge v p q|) ≤ 2*b * Real.sqrt M * slopeSize v := by
  have nn := (energy_nn v).trans en
  have ys : 0 ≤ slopeSize v := sq_nonneg _
  have y := squares v 1 (by decide)
  have i := inputSquares_sum v
  refine (sum_le_sum (fun q hq => at_target v q _ (size q hq))).trans ?_
  rw [← mul_sum,mul_assoc (2*b)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sq_le_sq₀ _ (by positivity : 0 ≤ Real.sqrt M * slopeSize v)).mp
  · refine (sum_mul_sq_le_sq_mul_sq G (fun q => profile 1 v.val q)
      (fun q => Real.sqrt (inputSquares v q))).trans ?_
    simp_rw [Real.sq_sqrt (inputSquares_nn v _)]
    rw [mul_pow,Real.sq_sqrt nn,show M * slopeSize v ^ 2 = slopeSize v * (M * slopeSize v) by ring]
    exact mul_le_mul
      ((y.summable.sum_le_tsum G (fun _ _ => sq_nonneg _)).trans_eq y.tsum_eq)
      (((i.summable.sum_le_tsum G (fun q _ => inputSquares_nn v q)).trans_eq
        i.tsum_eq).trans (mul_le_mul_of_nonneg_right en ys))
      (sum_nonneg fun q _ => inputSquares_nn v q) ys
  · exact sum_nonneg fun q _ => mul_nonneg
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (Real.sqrt_nonneg _)

end
end APulso.CutFlow
