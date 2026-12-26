import APulso.AtTime
import APulso.Intervals

/-! Right-endpoint cell integrals on an arbitrary finite partition.
The bound h is shared by the cells. An insertion splits a coast
without changing the scheduled impulse at its end. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
noncomputable section

/-- A partition from zero to the indicated time, allowing repeated nodes. -/
inductive Mesh (h : ℝ) : ℝ → Type where
  | start : Mesh h 0
  | step {s t : ℝ} (prev : Mesh h s) (order : s ≤ t) (width : t-s ≤ h) : Mesh h t

namespace Mesh
variable {h t : ℝ}

theorem nonneg (p : Mesh h t) : 0 ≤ t := by
  induction p with
  | start => exact le_rfl
  | step _ le _ ih => exact ih.trans le

def events : {t : ℝ} → Mesh h t → (ℝ → State) → List Instruction
  | _, .start, _ => []
  | t, @step _ s _ p _ _, P =>
      p.events P ++ [.coast (t-s), .kick (stateDifference (P t) (P s))]

/-- Insert at time τ. At a common clock the extra kick comes first. -/
def edited : {t : ℝ} → Mesh h t → (ℝ → State) → State → ℝ → List Instruction
  | _, .start, _, d, _ => [.kick d]
  | t, @step _ s _ p _ _, P, d, τ =>
      if τ ≤ s then p.edited P d τ ++ [.coast (t-s), .kick (stateDifference (P t) (P s))]
      else p.events P ++ [.coast (τ-s), .kick d, .coast (t-s-(τ-s)),
        .kick (stateDifference (P t) (P s))]

end Mesh
end
end APulso
