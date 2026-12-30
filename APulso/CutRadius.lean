import APulso.CutCount
import APulso.CutReturn
import APulso.CutLoss

/-! Heat and transfer on the two sides of the same radial cut. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Brocot MeasureTheory
noncomputable section

def hot (v : State) (n : ℕ) :=
  slopeSize v - ∑ p ∈ ball n, profile 1 v.val p ^ 2

theorem hot_nn (v : State) (n : ℕ) : 0 ≤ hot v n := by
  have h := squares v 1 (by decide)
  exact sub_nonneg.mpr ((h.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq)

def heatTail (u : ℝ → State) (r T : ℝ) (n : ℕ) := ∫ t in r..T, hot (u t) n

def flux (u : ℝ → State) (r T : ℝ) (n : ℕ) := ∫ t in r..T, out (u t) (ball n)

theorem hot_integrable {u g : ℝ → State} {s T r : ℝ}
    (h : Run u g s T) (hr : r ∈ Set.Ico s T) (n : ℕ) :
    IntervalIntegrable (fun t => hot (u t) n) volume r T := by
  refine IntervalIntegrable.sub ?_ (heat_integrable h hr (ball n))
  apply h.slope_integrable.mono_set
  rw [Set.uIcc_of_le hr.2.le,Set.uIcc_of_le h.lt.le]
  exact Set.Icc_subset_Icc_left hr.1

end
end APulso.CutFlow
