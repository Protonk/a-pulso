import APulso.CommonForce
import APulso.Mixed

/-! A disturbance on a given background retains both mixed advections
and its own nonlinear evolution. Adding it to the background recovers
exactly the equation with the same applied force. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set
noncomputable section

structure Disturbance (u w : ℝ → State) (s t : ℝ) : Prop where
  regular : ContinuousOn (fun x => hilbert3 (w x)) (Icc s t)
  equation : ∀ x ∈ Ico s t, ∀ k, HasDerivWithinAt (fun y => (w y).val k)
    (vectorField 1 (w x).val k + Mixed.cross (u x) (w x) k) (Ici x) x

variable {u v w : ℝ → State} {f : ℝ → Coeffs} {s t : ℝ}

private theorem field_add (a d : State) (k : Lattice) :
    vectorField 1 (addKick a d).val k =
      vectorField 1 a.val k + (vectorField 1 d.val k + Mixed.cross a d k) := by
  have e := congrFun (Mixed.field_sum a d) k
  rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg] at e
  rw [sub_eq_iff_eq_add.mp e, add_assoc]

theorem Disturbance.arc (hw : Disturbance u w s t) (hu : Arc u f s t) :
    Arc (fun x => addKick (u x) (w x)) f s t := by
  constructor
  · apply (hu.regular.add hw.regular).congr
    intro x _
    apply lp.ext
    funext k
    exact smul_add (length k ^ 3) ((u x).val k) ((w x).val k)
  · intro x hx k
    rw [field_add, add_right_comm]
    exact (hu.equation x hx k).add (hw.equation x hx k)

theorem Arc.disturbance (hu : Arc u f s t) (hv : Arc v f s t) :
    Disturbance u (fun x => stateDifference (v x) (u x)) s t := by
  refine ⟨difference_cont hv.regular hu.regular, ?_⟩
  intro x hx k
  have e := field_add (u x) (stateDifference (v x) (u x)) k
  rw [show addKick (u x) (stateDifference (v x) (u x)) = v x from
    Subtype.ext (add_sub_cancel _ _)] at e
  have d := hu.difference_equation hv hx k
  rw [e, add_sub_cancel_left] at d
  exact d

/-- A solution for the disturbance is equivalent to a second actual
arc under the unchanged force, without a smallness assumption. -/
theorem Arc.disturbance_iff (hu : Arc u f s t) :
    Disturbance u w s t ↔ Arc (fun x => addKick (u x) (w x)) f s t := by
  refine ⟨fun hw => hw.arc hu, fun hv => ?_⟩
  have e : (fun x => stateDifference (addKick (u x) (w x)) (u x)) = w :=
    funext fun _ => Subtype.ext (add_sub_cancel_left _ _)
  exact e ▸ hu.disturbance hv

/-- The zero Fourier row vanishes by admissibility. Every other row
has strictly positive inverse-frequency weight. -/
theorem minusOne_sub_eq_zero_iff (a b : State) : minusOne (a.val - b.val) = 0 ↔ a = b := by
  refine ⟨fun h => ?_, by rintro rfl; simp [minusOne, negativeRow]⟩
  apply Subtype.ext
  funext k
  by_cases hk : k = 0
  · rw [hk, a.property.1.1, b.property.1.1]
  have row := NegativeBound.state (stateDifference a b) {k}
  rw [Finset.sum_singleton] at row
  change (length k)⁻¹ * ‖a.val k - b.val k‖ ≤ minusOne (a.val - b.val) at row
  have pos := inv_pos.mpr (zero_lt_one.trans_le (frequency_gap hk))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right (row.trans_eq h) pos))

/-- Any two supplied arcs with the same starting state and force agree
throughout their common interval. -/
theorem Arc.unique (hu : Arc u f s t) (hv : Arc v f s t) (init : u s = v s) :
    EqOn u v (Icc s t) := by
  intro x hx
  have zero : 3 * minusOne ((v s).val - (u s).val) = 0 := by
    rw [(minusOne_sub_eq_zero_iff _ _).mpr init.symm, mul_zero]
  have pos : 0 < arcWeight u s x := Real.exp_pos _
  have cmp := (hu.restrict le_rfl hx.2).compare (hv.restrict le_rfl hx.2) hx.1 (zero.trans_lt pos)
  have bound := (le_add_of_nonneg_left (abs_nonneg _)).trans (cmp.trans_eq zero)
  have le := nonpos_of_mul_nonpos_right bound (mul_pos (by norm_num) pos)
  exact ((minusOne_sub_eq_zero_iff _ _).mp (le_antisymm le (minusOne_nonneg _))).symm

end
end APulso
