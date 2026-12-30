import APulso.TerminalRows
import APulso.BrocotRate

/-! The energy above half the lower radius of a dyadic shell.
The same quantity is available on every attained prefix. -/

namespace APulso.LineSupply
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set
noncomputable section

def high (n : ℕ) (v : State) : ℝ :=
  ∑' q, if (2:ℝ)^n ≤ 2 * length q then ‖v.val q‖ ^ 2 else 0

theorem energy_sum (v : State) : HasSum (fun q => ‖v.val q‖^2) (energy v) := by
  simpa [profile, Brocot.energy_eq] using Brocot.squares v 0 (by decide)

theorem high_sum (n : ℕ) (v : State) :
    HasSum (fun q => if (2:ℝ)^n ≤ 2 * length q then ‖v.val q‖ ^ 2 else 0) (high n v) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun q => by split <;> positivity)
    (fun q => by split <;> simp) (energy_sum v).summable

theorem high_nn (n : ℕ) (v : State) : 0 ≤ high n v :=
  tsum_nonneg fun q => by split <;> positivity

theorem high_cont {u : ℝ → State} {f : ℝ → Coeffs} {s t : ℝ}
    (arc : Arc u f s t) (n : ℕ) : ContinuousOn (fun r => high n (u r)) (Icc s t) := by
  let w (q : Lattice) : ℝ := if (2:ℝ)^n ≤ 2 * length q then 1 else 0
  have hw (q) : 0 ≤ w q ∧ w q ≤ length q ^ 2 := by
    unfold w
    split
    · rename_i h
      have ne : q ≠ 0 := by
        rintro rfl
        have z : length 0 = 0 := by simp [length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        rw [z, mul_zero] at h
        exact (not_le.mpr (by positivity)) h
      exact ⟨zero_le_one, one_le_pow₀ (frequency_gap ne)⟩
    exact ⟨le_rfl, sq_nonneg _⟩
  apply (((Brocot.reader hw).continuous.comp_continuousOn arc.regular).norm.pow 2).congr
  intro r _
  refine Eq.trans ?_ (Brocot.read_meter hw (u r)).symm
  exact tsum_congr fun q => by simp [w, ite_mul]

end
end APulso.LineSupply
