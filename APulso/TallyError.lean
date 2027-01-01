import APulso.TallyStripBalance

/-! All forcing history on rows beyond R costs O(R⁻²) by placing
one spatial derivative on each factor. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Brocot

theorem error_tail {u g : ℝ → State} {s r T : ℝ} (run : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 1 ≤ R → ∀ F : Finset Lattice, (∀ p ∈ F, R ≤ length p) →
      R^2 * (∑ p ∈ F, rowError u g r T p) ≤ B := by
  have cont : ContinuousOn (fun q => slopeSize (g q)) (Icc s T) := by
    refine (((lowerOperator 2).continuous.comp_continuousOn run.force3).norm.pow 2).congr ?_
    intro q _
    have h := lower_operator_norm (g q) (by decide : 1 ≤ 3)
    rw [show 3-1 = 2 by decide] at h
    exact congrArg (· ^ 2) h.symm
  have hi := (run.slope_integrable.add (cont.intervalIntegrable_of_Icc run.lt.le)).mono_set
    (show uIcc r T ⊆ uIcc s T by
      rw [uIcc_of_le hr.2.le,uIcc_of_le run.lt.le]
      exact Icc_subset_Icc_left hr.1)
  let B := ∫ q in r..T, slopeSize (u q) + slopeSize (g q)
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),fun R one F high =>
    le_trans ?_ (le_max_right ..)⟩
  let f (p : Lattice) (q : ℝ) := |2 * inner ℝ ((u q).val p) ((g q).val p)|
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume r T := rowError_integrable run hr p
  have all : IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume r T := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  change R^2 * (∑ p ∈ F, ∫ q in r..T, f p q) ≤ B
  rw [← intervalIntegral.integral_finsetSum each,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hr.2.le (all.const_mul _) hi ?_
  intro q _
  have cap (v : State) : ∑ p ∈ F, profile 1 v.val p ^ 2 ≤ slopeSize v := by
    have h := squares v 1 (by decide)
    exact (h.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq
  refine le_trans ?_ (add_le_add (cap (u q)) (cap (g q)))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [f,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),profile,pow_one,mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans one) (high p hp) 2)
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) zero_le_two) (by positivity)
    (sq_nonneg _)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [sq_nonneg (‖(u q).val p‖ - ‖(g q).val p‖)]) (sq_nonneg _)

end
end APulso.CutFlow
