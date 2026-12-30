import APulso.CutSplit
import APulso.CutWeight

/-! Subtract the signed outflow to the horizon from a row's energy.
Their right derivatives contain the same nonlinear work, which cancels
before multiplication by the weight. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T h t : ℝ}

/-- The variable endpoint is the attained one, including at the start. -/
theorem terminal_out_rate (run : Run u g s T) (ht : t ∈ Ico s T) (p : Lattice) :
    HasDerivWithinAt (fun y => ∫ q in y..T, out (u q) {p})
      (-out (u t) {p}) (Ici t) t := by
  obtain ⟨b,tb,bT⟩ := exists_between ht.2
  have arc := run.arc b ⟨ht.1.trans tb.le,bT⟩
  have c : ContinuousOn (fun y => out (u y) {p}) (Icc t b) := by
    simp only [out, Finset.sum_singleton]
    exact ((((OutputMass.row_cont arc.regular p).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont arc p)).const_mul 2).neg).mono (Icc_subset_Icc_left ht.1)
  have ci := (c t ⟨le_rfl,tb.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE tb)
  have m := c.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
  rw [nhdsWithin_Icc_eq_nhdsGE tb] at m
  exact intervalIntegral.integral_hasDerivWithinAt_left (integrable run ht {p})
    (m.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)) (ci.mono Ioi_subset_Ici_self)

private theorem unpaid_rate (run : Run u g s T) (ht : t ∈ Ico s T) (p : Lattice) :
    HasDerivWithinAt (fun y => ‖(u y).val p‖^2 - (∫ q in y..T, out (u q) {p}))
      (-(2 * length p ^ 2) * ‖(u t).val p‖^2 + 2 * inner ℝ ((u t).val p) ((g t).val p))
      (Ici t) t := by
  obtain ⟨b,tb,bT⟩ := exists_between ht.2
  have arc := run.arc b ⟨ht.1.trans tb.le,bT⟩
  apply ((arc.equation t ⟨ht.1,tb⟩ p).norm_sq.fun_sub (terminal_out_rate run ht p)).congr_deriv
  simp only [vectorField, one_smul, PeriodicStability.laplacian, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, out, Finset.sum_singleton, LineWork.work]
  ring

def watchRate (u g : ℝ → State) (T h t : ℝ) (p : Lattice) : ℝ :=
  let a := 2 * length p ^ 2
  let w := watch a h (T - t)
  let m := watchSlope a h (T - t)
  (-(a * w + m)) * ‖(u t).val p‖^2 + m * (∫ q in t..T, out (u q) {p}) +
    w * (2 * inner ℝ ((u t).val p) ((g t).val p))

theorem watchRow_rate (run : Run u g s T) (ht : t ∈ Ico s T)
    (pos : 0 < h) (le : h ≤ T - t) (p : Lattice) :
    HasDerivWithinAt (fun y => watch (2 * length p ^ 2) h (T - y) *
      (‖(u y).val p‖^2 - (∫ q in y..T, out (u q) {p})))
      (watchRate u g T h t p) (Ici t) t := by
  have w := watch_deriv (show 0 ≤ 2 * length p ^ 2 by positivity) pos le
  apply (w.hasDerivWithinAt.fun_mul (unpaid_rate run ht p)).congr_deriv
  unfold watchRate
  ring

theorem watchRate_le (u g : ℝ → State) (pos : 0 < h) (le : h ≤ T - t) (p : Lattice) :
    watchRate u g T h t p ≤ 2 * h / (T - t)^2 * |∫ q in t..T, out (u q) {p}| +
      h / (T - t) * (‖(u t).val p‖^2 + ‖(g t).val p‖^2) -
      (if T - t ≤ 2*h then (1/12:ℝ) * profile 1 (u t).val p ^ 2 else 0) := by
  let a := 2 * length p ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  have force : 2 * inner ℝ ((u t).val p) ((g t).val p) ≤
      ‖(u t).val p‖^2 + ‖(g t).val p‖^2 := by
    have e := sq_nonneg ‖(u t).val p - (g t).val p‖
    rw [norm_sub_sq_real] at e
    linarith only [e]
  have cost := mul_le_mul_of_nonneg_left force (watch_nonneg ha pos le)
  have cost' := cost.trans (mul_le_mul_of_nonneg_right (watch_le ha pos le)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have paid : (if T - t ≤ 2*h then (1/12:ℝ) * profile 1 (u t).val p ^ 2 else 0) ≤
      (a * watch a h (T-t) + watchSlope a h (T-t)) * ‖(u t).val p‖^2 := by
    split
    · rename_i near
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (watch_lower ha pos le near) (sq_nonneg _))
      rw [profile, pow_one]
      unfold a
      exact le_of_eq (by ring)
    · exact mul_nonneg (watch_paid ha pos le) (sq_nonneg _)
  have shift : watchSlope a h (T-t) * (∫ q in t..T, out (u q) {p}) ≤
      2 * h / (T-t)^2 * |∫ q in t..T, out (u q) {p}| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (watchSlope_abs ha pos le) (abs_nonneg _)
  dsimp only [watchRate, a] at *
  linarith only [cost', paid, shift]

end
end APulso.CutFlow
