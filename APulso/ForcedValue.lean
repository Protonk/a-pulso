import APulso.Intrinsic
import Toromi.LifetimeGlobal

/-! Transport a terminal test backwards through a prescribed force.
The endpoint retains the distinction between failure and an attained
zero. For comparison, extend the discounted test by zero at failure. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure Set
noncomputable section
variable {g u : ℝ → State} {s t H : ℝ} {a b : State}

open scoped Classical in
/-- Discount and state at the horizon, when the horizon is attained. -/
def forcedEndpoint (g : ℝ → State) (s t : ℝ) (a : State) : Option (ℝ × State) :=
  if h : ∃ u : ℝ → State, s ≤ t ∧ u s = a ∧ Arc u (fun x => (g x).val) s t then
    some (arcWeight h.choose s t, h.choose t)
  else none

def forcedValue (g : ℝ → State) (s t : ℝ) (φ : State → ℝ) (a : State) : ℝ :=
  match forcedEndpoint g s t a with
  | some (q,y) => q * φ y
  | none => 0

theorem Arc.endpoint (hu : Arc u (fun x => (g x).val) s t) (st : s ≤ t) (init : u s = a) :
    forcedEndpoint g s t a = some (arcWeight u s t, u t) := by
  have h : ∃ v : ℝ → State, s ≤ t ∧ v s = a ∧ Arc v (fun x => (g x).val) s t :=
    ⟨u,st,init,hu⟩
  have eq := h.choose_spec.2.2.unique hu (h.choose_spec.2.1.trans init.symm)
  have same : arcWeight h.choose s t = arcWeight u s t := by
    unfold arcWeight
    congr 2
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le st]
    exact fun _ hx => congrArg (fun y : State => wiener y.val ^ 2) (eq hx)
  rw [forcedEndpoint, dif_pos h, same, eq (right_mem_Icc.mpr st)]

/-- On an ordered interval the missing endpoint is precisely the
absence of a forced arc with the given initial state. No terminal
test or unforced continuation is involved. -/
theorem forcedEndpoint_eq_none_iff (st : s ≤ t) :
    forcedEndpoint g s t a = none ↔
      ¬ ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t := by
  constructor
  · rintro miss ⟨u,init,hu⟩
    rw [hu.endpoint st init] at miss
    contradiction
  · intro dead
    rw [forcedEndpoint, dif_neg (fun h => dead ⟨_,h.choose_spec.2⟩)]

theorem Arc.value (hu : Arc u (fun x => (g x).val) s t) (st : s ≤ t) (init : u s = a)
    (φ : State → ℝ) : forcedValue g s t φ a = arcWeight u s t * φ (u t) := by
  rw [forcedValue, hu.endpoint st init]

theorem forcedValue_of_failure (φ : State → ℝ)
    (dead : ¬ ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t) :
    forcedValue g s t φ a = 0 := by
  rw [forcedValue, forcedEndpoint, dif_neg (fun h => dead ⟨_,h.choose_spec.2⟩)]

theorem forcedValue_test_pos_iff (st : s ≤ t) (φ : State → ℝ) :
    0 < forcedValue g s t φ a ↔
      ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t ∧ 0 < φ (u t) := by
  constructor
  · intro pos
    by_cases live : ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t
    · obtain ⟨u,init,hu⟩ := live
      rw [hu.value st init] at pos
      exact ⟨u,init,hu,pos_of_mul_pos_right pos (arcWeight_pos _ _ _).le⟩
    rw [forcedValue_of_failure _ live] at pos
    exact (lt_irrefl _ pos).elim
  · rintro ⟨u,init,hu,pos⟩
    rw [hu.value st init]
    exact mul_pos (arcWeight_pos _ _ _) pos

/-- The constant test detects attainment, even if G vanishes at the
terminal state. -/
theorem forcedValue_pos_iff (st : s ≤ t) :
    0 < forcedValue g s t (fun _ => 1) a ↔
      ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t := by
  simp only [forcedValue_test_pos_iff st, zero_lt_one, and_true]

/-- Testing with the constant one detects the option tag, even when
the attained velocity is zero or its unforced future is unknown. -/
theorem forcedEndpoint_isSome_iff (st : s ≤ t) :
    (forcedEndpoint g s t a).isSome ↔ 0 < forcedValue g s t (fun _ => 1) a := by
  rw [forcedValue_pos_iff st, ← not_not (a := ∃ u : ℝ → State,
    u s = a ∧ Arc u (fun x => (g x).val) s t), ← forcedEndpoint_eq_none_iff st]
  cases forcedEndpoint g s t a <;> simp

/-- Testing with G asks more. After reaching the forced endpoint, can
we run the unforced solution from that state for all future time? -/
theorem forcedSwitchOff_pos_iff (st : s ≤ t) :
    0 < forcedValue g s t observable a ↔
      ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t ∧
        PeriodicIVP.flow.limit (u t) = none := by
  simp only [forcedValue_test_pos_iff st, observable_pos_iff_global]

/-- A single terminal kick can attain the full discount. When the
endpoint exists the unique maximizer cancels its velocity. -/
theorem Arc.peak_iff (hu : Arc u (fun x => (g x).val) s t) (st : s ≤ t)
    (init : u s = a) (d : State) :
    forcedValue g s t (payoff [.kick d]) a = forcedValue g s t (fun _ => 1) a ↔
      d = cancel (u t) := by
  rw [hu.value st init, hu.value st init, mul_one, mul_eq_left₀ (arcWeight_pos _ _ _).ne',
    payoff_kick, payoff, observable_eq_one_iff]
  change (u t).val + d.val = 0 ↔ d = cancel (u t)
  rw [add_comm, eq_neg_iff_add_eq_zero.symm, ← cancel_val]
  exact Subtype.val_injective.eq_iff

/-- The constant test can be recovered from the full table of
discounted single-kick replies, including in the zero extension. -/
theorem forcedValue_peak (g : ℝ → State) (st : s ≤ t) (a : State) :
    IsGreatest (range fun d => forcedValue g s t (payoff [.kick d]) a)
      (forcedValue g s t (fun _ => 1) a) := by
  by_cases live : ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t
  · obtain ⟨u,init,hu⟩ := live
    refine ⟨⟨_,(hu.peak_iff st init _).mpr rfl⟩, ?_⟩
    rintro _ ⟨d,rfl⟩
    simp only [hu.value st init, mul_one]
    exact mul_le_of_le_one_right (arcWeight_pos _ _ _).le (payoff_le_one _ _)
  simp only [forcedValue_of_failure _ live]
  exact ⟨⟨a,rfl⟩,by rintro _ ⟨_,rfl⟩; exact le_rfl⟩

/-- Restart holds including failure on either interval. -/
theorem forcedValue_restart (g : ℝ → State) (st : s ≤ t) (ht : t ≤ H) (φ : State → ℝ)
    (a : State) :
    forcedValue g s H φ a = forcedValue g s t (forcedValue g t H φ) a := by
  by_cases live : ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s H
  · obtain ⟨u,init,hu⟩ := live
    rw [hu.value (st.trans ht) init, (hu.restrict le_rfl ht).value st init,
      (hu.restrict st le_rfl).value ht rfl, ← mul_assoc, hu.weight_mul le_rfl st ht le_rfl]
  rw [forcedValue_of_failure _ live]
  by_cases pre : ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t
  · obtain ⟨u,init,hu⟩ := pre
    have post : ¬ ∃ v : ℝ → State, v t = u t ∧ Arc v (fun x => (g x).val) t H := by
      rintro ⟨v,meet,hv⟩
      obtain ⟨w,start,hw⟩ := hu.glue hv st ht meet.symm
      exact live ⟨w,start.trans init,hw⟩
    rw [hu.value st init, forcedValue_of_failure _ post, mul_zero]
  rw [forcedValue_of_failure _ pre]

end
end APulso
