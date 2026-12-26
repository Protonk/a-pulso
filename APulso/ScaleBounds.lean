import APulso.Peg

/-! Exact interpolation allows a common positive multiplier. A fixed
budget constrains this multiplier both at late dates and at closely
spaced dates after any fixed positive delay. -/

namespace APulso.SlowMode
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.PeriodicStability
open Set Filter Real
noncomputable section

variable {x : State} {B a s t c η : ℝ}

private theorem radius_fall (live : t ∈ (flowPrefix x).attained) (hs : 0 ≤ s) (st : s ≤ t) :
    radius x t ≤ radius x s * exp (s-t) := by
  have h := mul_le_mul_of_nonneg_right (energy_decay live hs st) (exp_pos (-t)).le
  rw [mul_right_comm,mul_right_comm (exp (2*s)),← exp_add,← exp_add,
    show 2*t + -t = t by ring,show 2*s + -t = s+(s-t) by ring,exp_add s] at h
  rw [radius,radius,mul_right_comm (exp s)]
  exact h

/-- Integrating the feedback bound with the energy decay retained
gives a time-dependent bound on the change of the rescaled reading. -/
theorem center_step (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    (hs : 0 ≤ s) (st : s ≤ t) :
    |q.center x t - q.center x s| ≤ radius x s * (1 - exp (s-t)) := by
  let u := PeriodicIVP.flow.value x
  have cont := (q.signal_cont live).mono (Icc_subset_Icc_left hs)
  rw [← Real.norm_eq_abs]
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun r => q.center x r - q.center x s)
    (f' := fun r => exp r * q.read (bilinear (u r).val (u r).val q.k))
    (B := fun r => radius x s * (1 - exp (s-r))) (B' := fun r => radius x s * exp (s-r))
    (by unfold center; fun_prop) _ (by simp) (by fun_prop) _ _ (right_mem_Icc.mpr st)
  · intro r hr
    apply (((hasDerivAt_exp r).hasDerivWithinAt.mul
      (q.signal_rate live ⟨hs.trans hr.1,hr.2⟩)).sub_const _).congr_deriv
    unfold u
    ring
  · intro r _
    simpa using (((((hasDerivAt_id' r).const_sub s).exp).const_sub 1).const_mul
      (radius x s)).hasDerivWithinAt
  intro r hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  have at_r : r ∈ (flowPrefix x).attained :=
    ⟨hs.trans hr.1,fun _ h => hr.2.trans (live.2 _ h)⟩
  exact (mul_le_mul_of_nonneg_left (q.feedback (u r)) (exp_pos _).le).trans
    (radius_fall at_r hs hr.1)

/-- Opposite targets at two prescribed dates cost twice their common
magnitude. The estimate holds even without cancellation of the limit. -/
theorem scale_turn (q : SlowMode) (floor : exp (-B) ≤ observable x)
    (hs : 0 < s) (st : s ≤ t) (left : q.center x s = c) (right : q.center x t = -c) :
    2 * |c| ≤ exp s * peg B s * (1 - exp (s-t)) := by
  have h := q.center_step (global_of_floor floor t (hs.le.trans st)) hs.le st
  rw [abs_sub_comm,left,right,sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (peg_of_floor floor hs) (exp_pos _).le)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr st))))

/-- On any interval bounded away from release the same Lipschitz
constant works for every flow and every first-shell meter. -/
theorem center_lipschitz (q : SlowMode) (floor : exp (-B) ≤ observable x)
    (ha : 0 < a) (delay : a ≤ s) (st : s ≤ t) :
    |q.center x t - q.center x s| ≤ exp a * peg B a * (t-s) := by
  have live := global_of_floor floor
  have hs := ha.le.trans delay
  have bound : radius x s ≤ exp a * peg B a :=
    (radius_fall (live s hs) ha.le delay).trans
      ((mul_le_of_le_one_right (radius_nn x a)
        (exp_le_one_iff.mpr (sub_nonpos.mpr delay))).trans
          (mul_le_mul_of_nonneg_left (peg_of_floor floor ha) (exp_pos _).le))
  exact (q.center_step (live t (hs.trans st)) hs st).trans
    ((mul_le_mul_of_nonneg_left (show 1 - exp (s-t) ≤ t-s by
      linarith only [add_one_le_exp (s-t)]) (radius_nn x s)).trans
      (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr st)))

/-- At late dates the common magnitude must shrink even for a single
unit target when the limiting amplitude is prescribed to vanish. -/
theorem uniform_late_zero (nn : 0 ≤ B) (pos : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ (x : State) (q : SlowMode), exp (-B) ≤ observable x →
      q.amplitude x = 0 → |q.center x t| < η := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(peg_limit nn).eventually (gt_mem_nhds pos)]
    with t ht h x q floor zero
  have e := q.enclose (global_of_floor floor) ht.le
  rw [zero,sub_zero] at e
  exact e.trans_lt ((mul_le_mul_of_nonneg_left (peg_of_floor floor ht) (exp_pos t).le).trans_lt h)

end
end APulso.SlowMode
