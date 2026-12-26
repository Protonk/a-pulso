import APulso.Payoff

/-! The weight of the reference coast controls the growth of the field
gap while the initial separation is below a third of that weight. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Set

/-- If every stopped interval ends strictly below the threshold,
continuity rules out a first contact. -/
private theorem no_contact {t c : ℝ} {x : ℝ → ℝ}
    (cont : ContinuousOn x (Icc 0 t)) (start : x 0 < c)
    (step : ∀ s ∈ Icc 0 t, (∀ u ∈ Icc 0 s, x u ≤ c) → x s < c) :
    ∀ s ∈ Icc 0 t, x s ≤ c := by
  by_contra! hit
  obtain ⟨r, hr, above⟩ := hit
  let S := Icc 0 t ∩ x ⁻¹' Ici c
  have compact : IsCompact S :=
    cont.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc c
  obtain ⟨s, first⟩ := compact.exists_isLeast ⟨r, hr, above.le⟩
  have hs := first.1.1
  apply (step s hs ?_).not_ge first.1.2
  intro u hu
  by_contra! past
  have ut := hu.2.trans hs.2
  obtain ⟨v, hv, eq⟩ := intermediate_value_Icc hu.1
    (cont.mono (Icc_subset_Icc_right ut)) ⟨start.le, past.le⟩
  have sv : s ≤ v := first.2 (show v ∈ S from ⟨⟨hv.1, hv.2.trans ut⟩, eq.ge⟩)
  rw [le_antisymm hv.2 (hu.2.trans sv)] at eq
  exact past.ne' eq

private theorem stopped_distance (a b : State) {t : ℝ}
    (ha : t ∈ (flowPrefix a).attained) (hb : t ∈ (flowPrefix b).attained)
    (stop : ∀ s ∈ Icc 0 t, trajectoryDistance a (PeriodicIVP.flow.value b) s ≤ 1/3) :
    Real.exp (-flowAction b t) * trajectoryDistance a (PeriodicIVP.flow.value b) t ≤
      minusOne (a.val - b.val) := by
  have h := trajectory_stopped a (PeriodicIVP.flow.value b) (fun _ _ => 0) (fun _ => 0)
    ha.1 ha.2 (PeriodicIVP.flow.continuous3 b t hb.1 hb.2) continuousOn_const
    (by
      intro s hs k
      simpa only [add_zero] using OpeningWeight.coefficient_right PeriodicIVP.flow b k hs.1
        (fun n hn => hs.2.trans (hb.2 n hn)))
    (fun _ _ _ => by simp [negativeRow]) stop
  have d := (le_add_of_nonneg_left (abs_nonneg _)).trans h
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero, PeriodicIVP.flow.initial] at d
  change 3 * Real.exp (-flowAction b t) * trajectoryDistance a (PeriodicIVP.flow.value b) t ≤
    3 * minusOne (a.val - b.val) at d
  linarith

/-- The final reference weight is the smallest on the coast. If it
exceeds three times the initial distance, the stopped estimate extends
to the entire common interval of attainment. -/
theorem coast_distance (a b : State) {t : ℝ}
    (ha : t ∈ (flowPrefix a).attained) (hb : t ∈ (flowPrefix b).attained)
    (small : 3 * minusOne (a.val - b.val) < Real.exp (-flowAction b t)) :
    Real.exp (-flowAction b t) *
      minusOne ((PeriodicIVP.flow.value a t).val - (PeriodicIVP.flow.value b t).val) ≤
        minusOne (a.val - b.val) := by
  apply stopped_distance a b ha hb
  apply no_contact
  · exact (difference_masses (PeriodicIVP.flow.continuous3 a t ha.1 ha.2)
      (PeriodicIVP.flow.continuous3 b t hb.1 hb.2)).1
  · simp only [trajectoryDistance, PeriodicIVP.flow.initial]
    linarith [discount_le_one hb]
  · intro s hs stop
    have sa : s ∈ (flowPrefix a).attained := (exactWeight a).live_prefix hs.1 hs.2 ha
    have sb : s ∈ (flowPrefix b).attained := (exactWeight b).live_prefix hs.1 hs.2 hb
    have lower : Real.exp (-flowAction b t) ≤ Real.exp (-flowAction b s) :=
      Real.exp_le_exp.mpr (neg_le_neg ((flowPrefix b).mono sb hb hs.2))
    apply (mul_lt_mul_iff_right₀ (Real.exp_pos (-flowAction b s))).mp
    linarith only [stopped_distance a b sa sb stop, small, lower]

end APulso
