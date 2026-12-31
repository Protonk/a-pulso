import APulso.ModeShift
import APulso.RowSymbols
import Toromi.LifetimeSmoothing

/-! Recover uniform Fourier bounds for a smooth force and a smooth datum
from the velocity fields on the periodic cover. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.TorusSeries Set
open scoped ContDiff
noncomputable section

private def injectComponent (j : Fin 3) : ℂ →L[ℝ] CVec :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => PiLp.single 2 j x
    map_add' := fun _ _ => PiLp.single_add 2 j
    map_smul' := fun r x => by
      ext i
      by_cases h : i = j <;> simp [h] }

/-- Converse to Rows.component. The three injections have norm one. -/
theorem Rows.of_components {I : Set ℝ} {n : ℕ} {u : ℝ → Coeffs}
    (h : ∀ j, Rows I n (fun t k => u t k j)) : Rows I n u := by
  have row (j : Fin 3) : Rows I n (fun t k => (PiLp.single 2 j (u t k j) : CVec)) := by
    apply (h j).map (fun _ => injectComponent j) 0 1 zero_le_one
    intro k x
    change ‖(PiLp.single 2 j x : CVec)‖ ≤ _
    rw [PiLp.norm_single, pow_zero, one_mul, one_mul]
  convert ((row 0).add (row 1)).add (row 2) using 1
  funext t k
  ext j
  fin_cases j <;> simp

theorem physical_rows {s H : ℝ} (st : s < H) {g : ℝ → State}
    (phys : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => velocity (g z.1).val j z.2)
      (Icc s H ×ˢ univ)) :
    ∀ n, Rows (Icc s H) n (fun t => (g t).val) := by
  intro n
  apply Rows.of_components
  intro j
  refine smooth_coefficients (a := fun t k => (g t).val k j) st ?_ (phys j) n
  intro t _
  have mass := (GlobalControl.summable_masses (g t).property.1.1
    (lower_order (g t).property.1.1 (by decide : 3 ≤ 5) (g t).property.2)).2.1
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => PiLp.norm_apply_le ((g t).val k) j) mass

/-- A constant path lets spatial smoothness at one date supply the
initial bounds in Arc.rapid_rows. -/
theorem rapid_initial {a : State} (h : Lifetime.SpatiallySmooth a) :
    ∀ n : ℕ, ∃ C : ℝ, ∀ k, length k ^ n * ‖a.val k‖ ≤ C := by
  have rows := physical_rows zero_lt_one (g := fun _ => a)
    (fun j => ((h j).comp contDiff_snd).contDiffOn) 0
  intro n
  obtain ⟨C,cap⟩ := rows.rapid n
  exact ⟨C, cap 0 (left_mem_Icc.mpr zero_le_one)⟩

end
end APulso
