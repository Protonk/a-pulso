import APulso.ForcedValue

/-! Two tests for a prescribed force. Compare a scalar coefficient and its
first derivative on the half-line, then change the force beyond a horizon. -/

namespace APulso.Workshop
open Real Set Toromi.SuccessorProcedure
open scoped ContDiff
noncomputable section

def oscillatingAmplitude (t : ℝ) : ℝ := exp (-t) * sin (exp t)

theorem oscillatingAmplitude_contDiff : ContDiff ℝ ∞ oscillatingAmplitude := by
  unfold oscillatingAmplitude
  fun_prop

theorem oscillatingAmplitude_bound (t : ℝ) : |oscillatingAmplitude t| ≤ exp (-t) := by
  rw [oscillatingAmplitude, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)

theorem oscillatingAmplitude_deriv (t : ℝ) :
    deriv oscillatingAmplitude t = cos (exp t) - oscillatingAmplitude t := by
  have h := ((hasDerivAt_id' t).neg.exp).mul (hasDerivAt_exp t).sin
  unfold oscillatingAmplitude
  refine h.deriv.trans ?_
  simp only [Pi.neg_apply]
  rw [show exp (-t) * (cos (exp t) * exp t) = cos (exp t) by
    rw [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]]
  ring

/-- At arbitrarily late dates the phase completes a whole number of turns. -/
theorem oscillatingAmplitude_deriv_one (H : ℝ) :
    ∃ t > H, deriv oscillatingAmplitude t = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp H / (2 * π))
  have late := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn
  have pos := (exp_pos H).trans late
  refine ⟨log (n * (2 * π)), (lt_log_iff_exp_lt pos).mpr late, ?_⟩
  rw [oscillatingAmplitude_deriv, oscillatingAmplitude, exp_log pos, cos_nat_mul_two_pi,
    show sin (n * (2 * π)) = 0 by simpa using sin_nat_mul_two_pi_sub 0 n, mul_zero, sub_zero]

theorem oscillatingAmplitude_deriv_no_decay_bound :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 < t → |deriv oscillatingAmplitude t| ≤ C / (1 + t) := by
  rintro ⟨C, bound⟩
  obtain ⟨t, late, hit⟩ := oscillatingAmplitude_deriv_one (max C 0)
  obtain ⟨large, pos⟩ := max_lt_iff.mp late
  have h := bound t pos
  rw [hit, abs_one] at h
  exact h.not_gt ((div_lt_one (by positivity)).mpr (by linarith))

/-- The arc tests the force only on [s,H). This preserves both the attained
pair of discount and velocity and the possibility of a missing endpoint. -/
theorem forcedEndpoint_eq_of_eqOn_Ico {f g : ℝ → State} {s H : ℝ} (st : s ≤ H)
    (heq : EqOn f g (Ico s H)) (a : State) :
    forcedEndpoint f s H a = forcedEndpoint g s H a := by
  have copy {v j k : ℝ → State} (same : EqOn j k (Ico s H))
      (arc : Arc v (fun r => (j r).val) s H) : Arc v (fun r => (k r).val) s H := by
    refine ⟨arc.regular, fun t ht p => ?_⟩
    rw [← same ht]
    exact arc.equation t ht p
  by_cases live : ∃ v, v s = a ∧ Arc v (fun t => (f t).val) s H
  · obtain ⟨v, init, arc⟩ := live
    rw [arc.endpoint st init, (copy heq arc).endpoint st init]
  · rw [(forcedEndpoint_eq_none_iff st).mpr live, eq_comm, forcedEndpoint_eq_none_iff st]
    rintro ⟨v, init, arc⟩
    exact live ⟨v, init, copy heq.symm arc⟩

end
end APulso.Workshop
