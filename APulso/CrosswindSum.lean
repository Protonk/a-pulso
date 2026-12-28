import APulso.CrosswindGlobal
import APulso.CarryReflection

/-! Two reflections about the same midpoint turn vertical linearity
over a moving planar velocity into an identity of whole coasts. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.Lifetime Toromi.SuccessorProcedure
open APulso.Interference APulso.Interference.Cosine
noncomputable section

theorem state_add (α β a : ℂ) :
    (state (α+β) a).val = (state α a).val + (state β a).val - (state 0 a).val := by
  ext k i
  simp only [Pi.sub_apply,Pi.add_apply,atRow,Launch.raw,Profile.launch,profile]
  split_ifs <;> simp [Z,mul_add] <;> fin_cases i <;> simp [Matrix.cons_val_two] <;> ring

private theorem reflect (x y a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (PeriodicIVP.flow.value (state y a) t).val =
    (PeriodicIVP.flow.value (state ((x+y)/2) a) t).val -
    ((PeriodicIVP.flow.value (state x a) t).val -
      (PeriodicIVP.flow.value (state ((x+y)/2) a) t).val) := by
  let c := (x+y)/2
  have init : (state y a).val = (state c a).val - ((state x a).val - (state c a).val) := by
    have h := state_add c c a
    rw [show c+c = x+y by unfold c; ring,state_add x y a] at h
    rw [sub_sub_eq_add_sub]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact sub_left_inj.mp h)
  have arc := (Arc.of_coast (live x a ht)).mirror_vertical (Arc.of_coast (live c a ht))
    (by
      intro r hr k hk
      exact sub_eq_zero.mp ((vertical c a hr.1).plane k hk) |>.trans ((base a hr.1).plane k hk))
    (by
      intro r hr
      simpa only [sub_sub_sub_cancel_right] using (vertical x a hr.1).sub (vertical c a hr.1))
  simp only [neg_zero] at arc
  have eq := Arc.unique (Arc.of_coast (live y a ht)) arc (by
    simp only [PeriodicIVP.flow.initial]
    exact Subtype.ext init)
  exact congrArg Subtype.val (eq (Set.right_mem_Icc.mpr ht))

theorem coast_add (α β a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (PeriodicIVP.flow.value (state (α+β) a) t).val =
    (PeriodicIVP.flow.value (state α a) t).val + (PeriodicIVP.flow.value (state β a) t).val -
    (PeriodicIVP.flow.value (state 0 a) t).val := by
  have h := reflect (α+β) 0 a ht
  rw [add_zero] at h
  rw [h,reflect α β a ht]
  abel

end
end APulso.Crosswind
