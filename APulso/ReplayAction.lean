import APulso.CommonForce

/-! A common force controls the action of a perturbed path through the
action of its reference path and the size of the opening kick. -/

namespace APulso.Arc
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set
noncomputable section

theorem action_after_kick {v u : ℝ → State} {f : ℝ → Coeffs} {s H r : ℝ}
    (base : Arc u f s H) (hv : Arc v f s H) (st : s ≤ H) (hr : 0 ≤ r)
    (small : r ≤ 1/8) (jump : minusOne ((v s).val - (u s).val) ≤ r)
    (cost : (∫ t in s..H, (wiener (u t).val)^2) ≤ r^2) :
    (∫ t in s..H, (wiener (v t).val)^2) ≤ 16*r^2 := by
  let A t := wiener (u t).val
  let B t := wiener (v t).val
  let w t := (v t).val - (u t).val
  let D t := wiener (w t)
  let E t := plusOne (w t)
  have ca : ContinuousOn A (Icc s H) :=
    (path_masses base.regular (fun x _ => (u x).property.1.1) (fun _ _ _ => rfl)).2.1
  have cb : ContinuousOn B (Icc s H) :=
    (path_masses hv.regular (fun x _ => (v x).property.1.1) (fun _ _ _ => rfl)).2.1
  have cw := difference_masses hv.regular base.regular
  have cd : ContinuousOn D (Icc s H) := cw.2.1
  have ce : ContinuousOn E (Icc s H) := cw.2.2
  have ia := (ca.pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) st
  have ib := (cb.pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) st
  have id2 := (cd.pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) st
  have ie := ce.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) st
  have bound (t : ℝ) (ht : t ∈ Icc s H) : D t ^ 2 ≤ 2*r * E t := by
    have early : (∫ x in s..t, A x ^ 2) ≤ r^2 :=
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) ia).trans cost
    have half : 1/2 ≤ arcWeight u s t := by
      apply le_trans _ (Real.add_one_le_exp _)
      change 1/2 ≤ -(∫ x in s..t, A x ^ 2) + 1
      nlinarith
    have cmp := (base.restrict le_rfl ht.2).compare (hv.restrict le_rfl ht.2) ht.1
      (by linarith)
    have m : minusOne (w t) ≤ 2*r := by
      have nn := mul_le_mul_of_nonneg_right half (minusOne_nonneg (w t))
      change |arcWeight v s t - arcWeight u s t| + 3 * arcWeight u s t *
        minusOne (w t) ≤ 3 * minusOne (w s) at cmp
      change minusOne (w s) ≤ r at jump
      linarith only [nn,cmp,jump,abs_nonneg (arcWeight v s t - arcWeight u s t)]
    exact (wiener_interpolation (stateDifference (v t) (u t))).trans
      (mul_le_mul_of_nonneg_right m (tsum_nonneg fun _ =>
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)))
  have dw := intervalIntegral.integral_mono_on st id2 (ie.const_mul (2*r)) bound
  rw [intervalIntegral.integral_const_mul] at dw
  have young := intervalIntegral.integral_mono_on st
    (((ca.mul cd).add ((cd.pow 2).div_const 2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) st)
    ((ia.div_const 2).add id2)
    (show ∀ t ∈ Icc s H, A t * D t + D t ^ 2 / 2 ≤ A t ^ 2 / 2 + D t ^ 2 from
      fun t _ => by nlinarith [sq_nonneg (A t - D t)])
  rw [intervalIntegral.integral_add (ia.div_const 2) id2,
    intervalIntegral.integral_div] at young
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at young dw
  have de := base.difference_integrated hv st
  change minusOne (w H) + (∫ t in s..H, E t) ≤ minusOne (w s) +
    ∫ t in s..H, A t * D t + D t ^ 2 / 2 at de
  change minusOne (w s) ≤ r at jump
  change (∫ t in s..H, A t ^ 2) ≤ r^2 at cost
  have diss : (∫ t in s..H, E t) ≤ 2*r := by
    have nn : 0 ≤ ∫ t in s..H, E t :=
      intervalIntegral.integral_nonneg st fun _ _ => tsum_nonneg fun _ =>
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    nlinarith only [de, jump, young, cost, dw, minusOne_nonneg (w H), hr,
      mul_le_mul_of_nonneg_right small nn, mul_le_mul_of_nonneg_right small hr]
  have total := intervalIntegral.integral_mono_on st ib ((ia.const_mul 2).add (id2.const_mul 2))
    (show ∀ t ∈ Icc s H, B t ^ 2 ≤ 2 * A t ^ 2 + 2 * D t ^ 2 from by
      intro t _
      have gap : |B t - A t| ≤ D t := wiener_gap (v t) (u t)
      nlinarith [sq_le_sq.mpr (gap.trans (le_abs_self _)), sq_nonneg (B t - 2*A t)])
  rw [intervalIntegral.integral_add (ia.const_mul 2) (id2.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at total
  simp only [Pi.pow_apply] at total
  change (∫ t in s..H, B t ^ 2) ≤ 16*r^2
  nlinarith only [total,cost,dw,mul_le_mul_of_nonneg_left diss hr,sq_nonneg r]

end
end APulso.Arc
