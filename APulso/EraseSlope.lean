import APulso.CarryRows

/-! A scalar trace that falls below every linear lower bound near the
endpoint must have zero terminal value and zero limiting derivative. -/

namespace APulso.Feedback
open Toromi.GlobalControl Set
open scoped Topology
noncomputable section

variable {f g : ℝ → ℝ} {s T : ℝ}

private theorem last_positive (st : s < T) (cf : ContinuousOn f (Icc s T)) (pos : 0 < f T) :
    ∃ r ∈ Ico s T, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc r T, c ≤ f x := by
  obtain ⟨c,hc,lt⟩ := exists_between pos
  have large : {x | c < f x} ∈ 𝓝[≤] T := by
    rw [← nhdsWithin_Icc_eq_nhdsLE st]
    exact Filter.Tendsto.eventually_const_lt lt (cf T ⟨st.le,le_rfl⟩)
  obtain ⟨r,rt,bound⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp large
  exact ⟨max s r,⟨le_max_left _ _,max_lt st rt⟩,c,hc,
    fun x hx => (show c < f x from bound ⟨(le_max_right _ _).trans hx.1,hx.2⟩).le⟩

private theorem last_increasing (st : s < T) (cf : ContinuousOn f (Icc s T))
    (cg : ContinuousOn g (Icc s T))
    (law : ∀ x ∈ Ico s T, HasDerivWithinAt f (g x) (Ici x) x)
    (zero : f T = 0) (pos : 0 < g T) :
    ∃ r ∈ Ico s T, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ico r T, c * (T-x) ≤ |f x| := by
  obtain ⟨r,hr,c,hc,bound⟩ := last_positive st cg pos
  refine ⟨r,hr,c,hc,fun x hx => ?_⟩
  have sx := hr.1.trans hx.1
  have dec := integrate_upper (g := fun _ => -c) hx.2.le
    (cf.neg.mono (Icc_subset_Icc_left sx)) continuousOn_const (by
      intro u hu
      exact ⟨_,(law u ⟨sx.trans hu.1,hu.2⟩).neg,
        neg_le_neg (bound u ⟨hx.1.trans hu.1,hu.2.le⟩)⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul, Pi.neg_apply, zero, Pi.neg_apply] at dec
  exact le_trans (by linarith only [dec]) (neg_le_abs (f x))

/-- If the terminal value or the limiting derivative is nonzero,
the trace has a linear lower bound on an entire terminal interval.
Only right derivatives strictly before the endpoint are required. -/
theorem last_linear (st : s < T) (cf : ContinuousOn f (Icc s T))
    (cg : ContinuousOn g (Icc s T))
    (law : ∀ x ∈ Ico s T, HasDerivWithinAt f (g x) (Ici x) x)
    (nz : f T ≠ 0 ∨ g T ≠ 0) :
    ∃ r ∈ Ico s T, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ico r T, c * (T-x) ≤ |f x| := by
  by_cases zero : f T = 0
  · rcases (nz.resolve_left (not_not.mpr zero)).lt_or_gt with neg|pos
    · simpa only [Pi.neg_apply,abs_neg] using last_increasing st cf.neg cg.neg
        (fun x hx => (law x hx).neg) (by simp [zero]) (neg_pos.mpr neg)
    · exact last_increasing st cf cg law zero pos
  obtain ⟨r,hr,c,hc,bound⟩ := last_positive st cf.abs (abs_pos.mpr zero)
  have delta := sub_pos.mpr st
  refine ⟨r,hr,c/(T-s),div_pos hc delta,fun x hx => ?_⟩
  apply le_trans _ (bound x ⟨hx.1,hx.2.le⟩)
  calc
    _ ≤ c/(T-s) * (T-s) := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (hr.1.trans hx.1) T) (div_pos hc delta).le
    _ = c := div_mul_cancel₀ _ delta.ne'

end
end APulso.Feedback
