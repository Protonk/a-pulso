import APulso.Arc

/-! The part of a product left by heat from one half-life earlier,
with a shorter comparison at the beginning of an attained interval. -/

namespace APulso.HeatCredit
open Real Set MeasureTheory
noncomputable section

variable {s b r : ℝ} {x : ℝ → ℝ}

def delay (r : ℝ) := log 2 / r

theorem delay_pos (hr : 0 < r) : 0 < delay r :=
  div_pos (log_pos (by norm_num)) hr

theorem half (hr : 0 < r) : exp (-r * delay r) = 1/2 := by
  rw [delay, show -r * (log 2 / r) = -log 2 by field_simp, exp_neg, exp_log (by norm_num), one_div]

/-- Use only the given history, including when it is shorter than the delay. -/
def carried (r s : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  let a := max s (t - delay r)
  exp (-r * (t-a)) * x a

theorem carried_nonneg (hx : ∀ t, 0 ≤ x t) (r s t : ℝ) : 0 ≤ carried r s x t :=
  mul_nonneg (exp_pos _).le (hx _)

theorem carried_cont (hr : 0 < r) (c : ContinuousOn x (Icc s b)) :
    ContinuousOn (carried r s x) (Icc s b) := by
  have a : Continuous (fun t => max s (t - delay r)) := by fun_prop
  have m : MapsTo (fun t => max s (t - delay r)) (Icc s b) (Icc s b) := by
    intro t ht
    exact ⟨le_max_left _ _, max_le (ht.1.trans ht.2)
      ((sub_le_self t (delay_pos hr).le).trans ht.2)⟩
  exact (show Continuous (fun t => exp (-r * (t - max s (t - delay r)))) by
    fun_prop).continuousOn.mul (c.comp a.continuousOn m)

private theorem initial (hr : 0 < r) (hx : 0 ≤ x s) (sb : s ≤ b) (short : b ≤ s + delay r) :
    (∫ t in s..b, carried r s x t) ≤ x s / r / 2 := by
  have eq : (∫ t in s..b, carried r s x t) =
      ∫ t in s..b, exp (-r * (t-s)) * x s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le sb]
    intro t ht
    simp only [carried, max_eq_left (sub_le_iff_le_add.mpr (ht.2.trans short))]
  have d (t : ℝ) : HasDerivAt (fun y => -exp (-r * (y-s)) / r) (exp (-r * (t-s))) t := by
    apply (((((hasDerivAt_id' t).sub_const s).const_mul (-r)).exp.neg).div_const r).congr_deriv
    field_simp
  have h : 1/2 ≤ exp (-r * (b-s)) := by
    rw [← half hr]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith only [short]) (neg_nonpos.mpr hr.le))
  rw [eq, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      ((show Continuous fun t => exp (-r * (t-s)) by fun_prop).intervalIntegrable _ _),
    sub_self, mul_zero, exp_zero]
  field_simp
  rw [neg_mul] at h
  linarith only [mul_le_mul_of_nonneg_right h hx]

/-- An earlier value can pay for only half of the later integral.
The extra term is exactly half of the full heat integral from the start. -/
theorem carried_bound (hr : 0 < r) (sb : s ≤ b) (c : ContinuousOn x (Icc s b))
    (hx : ∀ t, 0 ≤ x t) :
    (∫ t in s..b, carried r s x t) ≤ (x s / r + ∫ t in s..b, x t) / 2 := by
  rcases le_total b (s + delay r) with short | long
  · linarith only [initial hr (hx s) sb short,
      intervalIntegral.integral_nonneg (μ := volume) sb (fun t _ => hx t)]
  have left := le_add_of_nonneg_right (a := s) (delay_pos hr).le
  have first := initial hr (hx s) left le_rfl
  have last : (∫ t in s + delay r..b, carried r s x t) =
      1/2 * ∫ t in s..b - delay r, x t := by
    have eq : (∫ t in s + delay r..b, carried r s x t) =
        ∫ t in s + delay r..b, 1/2 * x (t - delay r) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le long]
      intro t ht
      simp only [carried, max_eq_right (le_sub_iff_add_le.mpr ht.1), sub_sub_cancel, half hr]
    rw [eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
      add_sub_cancel_right]
  have le := intervalIntegral.integral_mono_interval le_rfl (le_sub_iff_add_le.mpr long)
    (sub_le_self b (delay_pos hr).le) (ae_of_all _ hx)
    (c.intervalIntegrable_of_Icc sb (μ := volume))
  have cc := carried_cont hr c
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cc.mono (Icc_subset_Icc_right long)).intervalIntegrable_of_Icc left)
    ((cc.mono (Icc_subset_Icc_left left)).intervalIntegrable_of_Icc long)]
  linarith only [first, last, le]

end
end APulso.HeatCredit
