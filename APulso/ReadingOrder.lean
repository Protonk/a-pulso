import APulso.Pulse

/-! Strict ordering of switch-off readings from an ordered pair of
unforced futures. A finite action gap persists in the comparison of
the two infima. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Set
noncomputable section

variable {a b : State}

private theorem density_le {x : ℝ}
    (h : wiener (PeriodicIVP.flow.value b x).val ≤ wiener (PeriodicIVP.flow.value a x).val) :
    flowDensity b x ≤ flowDensity a x :=
  pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) h 2

/-- The excess action through any common attained time r gives a
multiplicative separation of the two readings. -/
theorem observable_gap_of_wiener
    (ordered : ∀ t, t ∈ (flowPrefix a).attained → t ∈ (flowPrefix b).attained →
      wiener (PeriodicIVP.flow.value b t).val ≤ wiener (PeriodicIVP.flow.value a t).val)
    {r : ℝ} (ra : r ∈ (flowPrefix a).attained) (rb : r ∈ (flowPrefix b).attained) :
    observable a * Real.exp (flowAction a r - flowAction b r) ≤ observable b := by
  by_cases pos : 0 < observable a
  · apply lower_bound
    intro t ht
    have pre (x : ℝ) (hx : x ∈ (flowPrefix a).attained) :
        observable a * Real.exp (flowAction a r - flowAction b r) ≤
          Real.exp (-flowAction a x + (flowAction a r - flowAction b r)) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (G_le_prefix _ hx) (Real.exp_pos _).le
    rcases le_total t r with tr | rt
    · apply (pre r ra).trans
      apply Real.exp_le_exp.mpr
      change _ ≤ -flowAction b t
      have mono : flowAction b t ≤ flowAction b r := (flowPrefix b).mono ht rb tr
      linarith only [mono]
    have ta : t ∈ (flowPrefix a).attained := (exactWeight a).global_of_pos pos t ht.1
    have tail : (∫ x in r..t, flowDensity b x) ≤ ∫ x in r..t, flowDensity a x := by
      have sub : Icc r t ⊆ Icc 0 t := Icc_subset_Icc_left ra.1
      apply intervalIntegral.integral_mono_on rt
        (((density_cont b ht.1 ht.2).mono sub).intervalIntegrable_of_Icc rt)
        (((density_cont a ta.1 ta.2).mono sub).intervalIntegrable_of_Icc rt)
      intro x hx
      exact density_le (ordered x ((exactWeight a).live_prefix (sub hx).1 hx.2 ta)
        ((exactWeight b).live_prefix (sub hx).1 hx.2 ht))
    apply (pre t ta).trans
    apply Real.exp_le_exp.mpr
    change _ ≤ -flowAction b t
    rw [action_split a ra.1 rt ta.2, action_split b rb.1 rt ht.2]
    linarith only [tail]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt pos) (Real.exp_pos _).le).trans
      (G_nonneg _)

/-- Strictness at a single time suffices by continuity of the two
densities. If the larger flow has zero reading, the positive reading
of b already separates them. -/
theorem observable_lt_of_wiener_at (hb : 0 < observable b)
    (ordered : ∀ t, t ∈ (flowPrefix a).attained → t ∈ (flowPrefix b).attained →
      wiener (PeriodicIVP.flow.value b t).val ≤ wiener (PeriodicIVP.flow.value a t).val)
    {s : ℝ} (hs : s ∈ (flowPrefix a).attained)
    (strict : wiener (PeriodicIVP.flow.value b s).val < wiener (PeriodicIVP.flow.value a s).val) :
    observable a < observable b := by
  by_cases ha : 0 < observable a
  case neg => exact (le_of_not_gt ha).trans_lt hb
  let r := s+1
  have hr : 0 < r := add_pos_of_nonneg_of_pos hs.1 zero_lt_one
  have ra : r ∈ (flowPrefix a).attained := (exactWeight a).global_of_pos ha r hr.le
  have rb : r ∈ (flowPrefix b).attained := (exactWeight b).global_of_pos hb r hr.le
  have ca := density_cont a hr.le ra.2
  have cb := density_cont b hr.le rb.2
  have gap : 0 < flowAction a r - flowAction b r := by
    rw [flowAction, flowAction, ← intervalIntegral.integral_sub
      (ca.intervalIntegrable_of_Icc hr.le) (cb.intervalIntegrable_of_Icc hr.le)]
    apply intervalIntegral.integral_pos hr (ca.sub cb)
    · exact fun x hx => sub_nonneg.mpr (density_le (ordered x
        ((exactWeight a).live_prefix hx.1.le hx.2 ra)
        ((exactWeight b).live_prefix hx.1.le hx.2 rb)))
    · refine ⟨s, ⟨hs.1, le_add_of_nonneg_right zero_le_one⟩, sub_pos.mpr ?_⟩
      exact (sq_lt_sq₀ (tsum_nonneg (fun _ => norm_nonneg _))
        (tsum_nonneg (fun _ => norm_nonneg _))).mpr strict
  exact (lt_mul_of_one_lt_right ha (Real.one_lt_exp_iff.mpr gap)).trans_le
    (observable_gap_of_wiener ordered ra rb)

theorem observable_lt_of_wiener (hb : 0 < observable b)
    (ordered : ∀ t, t ∈ (flowPrefix a).attained → t ∈ (flowPrefix b).attained →
      wiener (PeriodicIVP.flow.value b t).val ≤ wiener (PeriodicIVP.flow.value a t).val)
    (strict : wiener b.val < wiener a.val) : observable a < observable b := by
  apply observable_lt_of_wiener_at hb ordered (flowPrefix a).zero_mem
  simpa only [PeriodicIVP.flow.initial] using strict

end
end APulso
