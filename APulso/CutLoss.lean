import APulso.CutGain

/-! The outward sign of the signed row integral always has
a finite second moment. No join is assumed. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Finset MeasureTheory
open scoped Classical
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

def loss (u : ℝ → State) (r T : ℝ) (p : Lattice) : ℝ :=
  max (∫ t in r..T, out (u t) {p}) 0

theorem loss_nn (u : ℝ → State) (r T : ℝ) (p : Lattice) : 0 ≤ loss u r T p :=
  le_max_right _ _

theorem loss_bound (h : Run u g s T) (hr : r ∈ Set.Ico s T) (F : Finset Lattice) :
    (∑ p ∈ F, length p ^ 2 * loss u r T p) ≤
      Brocot.slopeSize (u r) + (∫ t in r..T, energy (g t)) := by
  let d (p) := ∫ t in r..T, out (u t) {p}
  let S := F.filter (fun p => 0 ≤ d p)
  let w (p) := length p ^ 2
  have lower : (0:ℝ) ≤ (∑ p ∈ S, w p * ‖trace u T p‖^2) +
      (∫ t in r..T, ∑ p ∈ S, w p * profile 1 (u t).val p ^ 2) := by
    have nn (p) : 0 ≤ w p := sq_nonneg _
    exact add_nonneg (sum_nonneg fun p _ => mul_nonneg (nn p) (sq_nonneg _))
      (intervalIntegral.integral_nonneg hr.2.le fun t _ =>
        sum_nonneg fun p _ => mul_nonneg (nn p) (sq_nonneg _))
  have bound := lower.trans (signed_weighted h hr S w (fun _ => sq_nonneg _) (fun _ => le_rfl))
  have eq : (∑ p ∈ S, w p * (-d p)) = -(∑ p ∈ F, length p ^ 2 * loss u r T p) := by
    simp only [mul_neg,sum_neg_distrib]
    congr 1
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    change (if 0 ≤ d p then length p ^ 2 * d p else 0) = length p ^ 2 * max (d p) 0
    split
    · rw [max_eq_left ‹_›]
    · rw [max_eq_right (le_of_not_ge ‹_›),mul_zero]
  rw [eq, ← sub_eq_add_neg] at bound
  exact sub_nonneg.mp bound

theorem losses (h : Run u g s T) (hr : r ∈ Set.Ico s T) :
    Summable (fun p => length p ^ 2 * loss u r T p) :=
  summable_of_sum_le (fun _ => mul_nonneg (sq_nonneg _) (loss_nn ..)) (loss_bound h hr)

theorem losses_linear (h : Run u g s T) (hr : r ∈ Set.Ico s T) :
    Summable (fun p => length p * loss u r T p) := by
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (loss_nn ..))
    (fun p => mul_le_mul_of_nonneg_right ?_ (loss_nn ..)) (losses h hr)
  by_cases hp : p = 0
  · simp [hp,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  exact le_self_pow₀ (frequency_gap hp) (by decide)

end
end APulso.CutFlow
