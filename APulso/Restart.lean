import APulso.Payoff

/-! Refining the clock of a single coast preserves all discounted
replies, even if that coast cannot be completed on the edited path. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set Real
noncomputable section

theorem split_coast (a : State) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s+t ∈ (flowPrefix a).attained) :
    s ∈ (flowPrefix a).attained ∧
    t ∈ (flowPrefix (PeriodicIVP.flow.value a s)).attained ∧
    PeriodicIVP.flow.value (PeriodicIVP.flow.value a s) t = PeriodicIVP.flow.value a (s+t) ∧
    flowAction a (s+t) = flowAction a s + flowAction (PeriodicIVP.flow.value a s) t := by
  have live : s ∈ (flowPrefix a).attained :=
    (exactWeight a).live_prefix hs (le_add_of_nonneg_right ht) h
  have tail := (restart_domain a hs live.2 ht).mpr h.2
  have agree (r : ℝ) (hr : r ∈ Icc 0 t) :
      PeriodicIVP.flow.value (PeriodicIVP.flow.value a s) r = PeriodicIVP.flow.value a (s+r) :=
    MaximalFourier.restart_agrees MildStrongTime.uniform_local a hs hr.1
      (fun n hn => (add_le_add (le_refl s) hr.2).trans_lt (h.2 n hn))
      (fun n hn => hr.2.trans_lt (tail n hn))
  refine ⟨live, ⟨ht,tail⟩, agree t ⟨ht,le_rfl⟩, ?_⟩
  rw [action_split a hs (le_add_of_nonneg_right ht) h.2]
  congr 1
  rw [← show (∫ r in 0..t, flowDensity a (s+r)) = ∫ r in s..s+t, flowDensity a r by
    rw [intervalIntegral.integral_comp_add_left, add_zero]]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro r hr
  simp only [flowDensity, agree r hr]

theorem coastValue_observable (a : State) {H : ℝ} (hH : 0 ≤ H) :
    coastValue H observable a = observable a := by
  by_cases live : H ∈ (flowPrefix a).attained
  · rw [coastValue_of_live _ live, ← observable_restart a live]
  rw [coastValue_of_dead _ live]
  apply le_antisymm (G_nonneg _)
  exact le_of_not_gt fun h => live ⟨hH, by simp [before, global_of_pos a h]⟩

theorem coastValue_split (φ : State → ℝ) (a : State) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    coastValue (s+t) φ a = coastValue s (coastValue t φ) a := by
  by_cases h : s+t ∈ (flowPrefix a).attained
  · obtain ⟨live,tail,eq,act⟩ := split_coast a hs ht h
    rw [coastValue_of_live _ h, coastValue_of_live _ live, coastValue_of_live _ tail,
      eq, act, neg_add, exp_add, mul_assoc]
  rw [coastValue_of_dead _ h]
  by_cases live : s ∈ (flowPrefix a).attained
  · have dead : t ∉ (flowPrefix (PeriodicIVP.flow.value a s)).attained :=
      fun ht' => h ⟨add_nonneg hs ht, (restart_domain a hs live.2 ht).mp ht'.2⟩
    rw [coastValue_of_live _ live, coastValue_of_dead _ dead, mul_zero]
  rw [coastValue_of_dead _ live]

theorem payoff_split_coast (cs : List Instruction) (a : State) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    payoff (.coast (s+t) :: cs) a = payoff (.coast s :: .coast t :: cs) a :=
  coastValue_split (payoff cs) a hs ht

end
end APulso
