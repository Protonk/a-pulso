import APulso.DoubleLoop
import APulso.Archive

/-! What survives the loss of the signed schedule? Keep the scalar trace,
net impulse and all answers to future experiments. On the two-loop pair
these data still leave two possible losses after withholding kick two. -/

namespace APulso
noncomputable section

/-- For two possible values with midpoint `v` and half-width `d`,
this characterizes every answer meeting an absolute tolerance. -/
theorem two_point_tolerance {v d x ε : ℝ} (hd : 0 ≤ d) :
    |x - (v + d)| ≤ ε ∧ |x - (v - d)| ≤ ε ↔ |x - v| + d ≤ ε := by
  rw [abs_le, abs_le, ← le_sub_iff_add_le, abs_le]
  constructor
  · rintro ⟨⟨hm, _⟩, ⟨_, hp⟩⟩
    constructor <;> linarith
  · rintro ⟨hm, hp⟩
    constructor <;> constructor <;> linarith

namespace DoubleLoop
open Replay Shear
variable {N : ℕ} (h : 0 < N)

/-- Any finite continuation of the two original runs gives the same
discounted answer, with the same domain of attained coasts. -/
theorem same_future :
    (execute h (actual true) (actual_valid true)).future =
      (execute h (actual false) (actual_valid false)).future := by
  apply (History.future_eq_iff _ _).mpr
  constructor
  · rw [actual_x, actual_x]
  · rw [execute_action, execute_action, actual_action, actual_action]

/-- Give the observer even the answers to *all* future tests, in
addition to the trace and the total signed field added. -/
def record (σ : Bool) :=
  Shear.record h (actual σ) (actual_valid σ)

theorem record_eq : record h true = record h false := by
  simp only [record, Shear.record, same_future, trace_eq, execute_impulse, actual_net]

/-- Ask instead for the negative logarithm of the Toromi reading
after replaying with slot two zeroed, keeping its clock. -/
def withoutLoss (σ : Bool) : ℝ :=
  terminalLoss h (omitSecond σ) (omit_valid σ)

theorem withoutLoss_eq (σ : Bool) :
    withoutLoss h σ = loss (run rest (omitSecond σ)) :=
  terminalLoss_eq h _ _

/-- An exact function of this retrospective answer is determined by
the record precisely when it agrees on the two reflected values. -/
theorem recover_iff {Y : Type*} (f : ℝ → Y) :
    Function.FactorsThrough (f ∘ withoutLoss h) (record h) ↔
      f (1/384 + 1/4096) = f (1/384 - 1/4096) := by
  constructor
  · intro hf
    simpa only [Function.comp_apply, withoutLoss_eq, omit_loss_true, omit_loss_false]
      using hf (record_eq h)
  · intro he σ τ _
    cases σ <;> cases τ <;>
      simp only [Function.comp_apply, withoutLoss_eq, omit_loss_true, omit_loss_false, he]

theorem not_recoverable : ¬Function.FactorsThrough (withoutLoss h) (record h) := by
  intro hf
  have e := hf (record_eq h)
  rw [withoutLoss_eq, withoutLoss_eq, omit_loss_true, omit_loss_false] at e
  norm_num at e

theorem magnitude (σ : Bool) : |withoutLoss h σ - 1/384| = 1/4096 := by
  rw [withoutLoss_eq]
  cases σ <;> norm_num [omit_loss_true, omit_loss_false]

/-- This is the full interval of admissible answers. At tolerance
1/4096 the original loss 1/384 is the only common answer. -/
theorem tolerance_iff (x ε : ℝ) :
    (∀ σ, |x - withoutLoss h σ| ≤ ε) ↔ |x - 1/384| + 1/4096 ≤ ε := by
  rw [← two_point_tolerance (by norm_num : (0:ℝ) ≤ 1/4096)]
  simp only [Bool.forall_bool, withoutLoss_eq, omit_loss_true, omit_loss_false, and_comm]

/-- Sharp tolerance for any estimator that uses only the record. -/
theorem estimate_iff (ε : ℝ) :
    (∃ f : _ → ℝ, ∀ σ, |f (record h σ) - withoutLoss h σ| ≤ ε) ↔ 1/4096 ≤ ε := by
  constructor
  · rintro ⟨f, hf⟩
    have hx : ∀ σ, |f (record h false) - withoutLoss h σ| ≤ ε := by
      intro σ
      have hσ := hf σ
      cases σ
      · exact hσ
      · rw [record_eq] at hσ
        exact hσ
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans ((tolerance_iff h _ _).mp hx)
  · intro he
    refine ⟨fun _ => 1/384, fun σ => ?_⟩
    rw [abs_sub_comm, magnitude]
    exact he

end DoubleLoop
end
end APulso
