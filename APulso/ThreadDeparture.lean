import APulso.ThreadBudget
import APulso.ThreadDynamics
import APulso.ThreadMoment
import APulso.VerticalReplay

/-! Integrate the backward weight inequalities on every row of the actual
filmed replay. The resulting estimate controls the contribution of the
whole vertical departure at switch-off. -/

namespace APulso.Thread
open Toromi Toromi.SuccessorProcedure Nine Real DrivenRows Set
noncomputable section

private theorem raw_law {z : ℤ → ℝ → ℂ} (hz : RowSystem z a 4 (1/2) 1)
    (m : ℤ) (t : ℝ) (ht : t ∈ Ico (1/2:ℝ) 1) :
    ∃ d : ℝ, HasDerivWithinAt (raw z m) d (Ici t) t ∧
      d ≤ -(m:ℝ)^2 * raw z m t + 2*exp (-(t-1/2))*(raw z (m-1) t + raw z (m+1) t) +
        a t * ‖direction m‖ := by
  obtain ⟨c,hd,cap⟩ := departure_law hz m t ht
  have dr := (response_deriv 1 (1/2) a_cont t).mul_const ‖direction m‖
  refine ⟨_,hd.add dr.hasDerivWithinAt,?_⟩
  have d : (m:ℝ)^2 * ‖direction m‖ = ‖direction m‖ := by
    by_cases eq : m = 1 ∨ m = -1
    · rcases eq with rfl|rfl <;> norm_num
    simp [direction,eq]
  conv_rhs => lhs; lhs; rhs; unfold raw
  linarith only [cap,congrArg (fun x => response 1 (1/2) t a * x) d]

/-- The weighted sum includes every transverse frequency. Even rows
are attenuated in the observation because the chosen phase is close to π/2. -/
theorem departure_bound {v : ℝ → State} (hv : Transverse a (a'+a) (1/2) 1 4 v) :
    (∑' m, weight m * ‖departure (change v a 4) a m 1‖) ≤
      2*(999/1000 * response 1 (1/2) 1 a - 42/100) := by
  have hz := change_system (x_arc a a' a_deriv (1/2) 1) hv.path hv.jump (by norm_num)
  have init (m : ℤ) : raw (change v a 4) m (1/2) = 0 := by
    rw [raw,departure,hz.init]
    simp [response]
  apply (transfer_budget (D := response 1 (1/2) 1 a) a_cont (raw_cont hz) (raw_nn hz)
    (raw_bound hz) init (raw_law hz) (fun _ => rfl) (fun _ => norm_nonneg _)).trans
  linarith only [moment]

end
end APulso.Thread
