import APulso.ForcedValue
import APulso.Restart
import APulso.GlobalArc

/-! A bound on attained prefixes is enough to estimate even the
zero-extended terminal test. If that bound leaves a strict margin,
one and the same run realizes every observation. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure Set
noncomputable section

variable {g : ℝ → State} {H ε : ℝ} {a : State}

/-- On a shorter prefix ask for the remaining unforced coast followed by
the requested test. If the target exceeds the error, this bounds the
prefix discount away from zero and forces attainment. -/
theorem forced_test_of_prefixes (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (bound : ∀ t ∈ Icc 0 H, ∀ u : ℝ → State, u 0 = a →
      Arc u (fun x => (g x).val) 0 t →
      ∀ ψ : State → ℝ, StableTest ψ →
      |arcWeight u 0 t * ψ (u t) - coastValue t ψ a| ≤ ε)
    {φ : State → ℝ} (test : StableTest φ) :
    |forcedValue g 0 H φ a - coastValue H φ a| ≤ ε := by
  by_cases hit : ∃ u : ℝ → State, u 0 = a ∧ Arc u (fun x => (g x).val) 0 H
  · obtain ⟨u,init,hu⟩ := hit
    rw [hu.value hH init]
    exact bound H (right_mem_Icc.mpr hH) u init hu φ test
  rw [forcedValue_of_failure _ hit, zero_sub, abs_neg, abs_of_nonneg (test.coast_range H a).1]
  by_contra! small
  apply hit
  apply forced_of_discount (left_mem_Icc.mpr hH) cg a (sub_pos.mpr small)
  intro t ht u init hu
  have low := (abs_le.mp (bound t ht u init hu _ (test.coast (H-t)))).1
  rw [← coastValue_split φ a ht.1 (sub_nonneg.mpr ht.2), show t+(H-t)=H by ring] at low
  have high : arcWeight u 0 t * coastValue (H-t) φ (u t) ≤ arcWeight u 0 t :=
    mul_le_of_le_one_right (arcWeight_pos _ _ _).le (test.coast_range _ _).2
  linarith only [low,high]

/-- One path witnesses every date, including the lower bound on the
discounted switch-off test. -/
theorem globalArc_of_gap (small : ε < observable a)
    (bound : ∀ H : ℝ, 0 ≤ H → |forcedValue g 0 H observable a - observable a| ≤ ε) :
    ∃ u : ℝ → State, u 0 = a ∧ GlobalArc u (fun t => (g t).val) ∧
      ∀ H : ℝ, 0 ≤ H → observable a - ε ≤ arcWeight u 0 H * observable (u H) := by
  have pos (H : ℝ) (ht : 0 ≤ H) : 0 < forcedValue g 0 H observable a := by
    linarith only [small,(abs_le.mp (bound H ht)).1]
  obtain ⟨u,init,arc⟩ := globalArc_of_prefixes (a := a) (f := fun t => (g t).val)
    (fun H ht => by
      obtain ⟨v,i,hv,_⟩ := (forcedSwitchOff_pos_iff ht).mp (pos H ht)
      exact ⟨v,i,hv⟩)
  refine ⟨u,init,arc,fun H ht => ?_⟩
  have low := (abs_le.mp (bound H ht)).1
  rw [(arc H ht).value ht init] at low
  linarith only [low]

end
end APulso
