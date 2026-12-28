import APulso.FourierFlip
import APulso.CrosswindGlobal

/-! Two reflections separate the real and imaginary parts of the
vertical launch when the added horizontal coefficient is imaginary. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine APulso.FourierFlip
open Complex (I)
noncomputable section

theorem axis_symmetries (x y : ℝ) :
    Fixed 2 2 (state x (y*I)) ∧ Fixed 0 2 (state (x*I) (y*I)) := by
  constructor <;> intro k <;> by_cases h : k ∈ keys
  all_goals try
    rw [off _ _ k h]
    ext j
    simp [conjVec]
  all_goals
    simp only [keys,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> ext j <;> fin_cases j <;>
      norm_num [phase,atRow,V,H,Launch.raw,Profile.launch,profile,Wave.rows,mode,
        X,Z,conjVec,Complex.I_sq,zpow_neg,Matrix.cons_val_two]

/-- With a real vertical amplitude, the centre is real, the marked
neighbour imaginary and the actual transporting coefficient real. -/
theorem real_axis (x : ℝ) {a : ℂ} (ha : a.re = 0) {t : ℝ} (ht : 0 ≤ t) :
    let u := (PeriodicIVP.flow.value (state x a) t).val
    (u (V 0) 2).im = 0 ∧ (u target 2).re = 0 ∧ (u (H 1) 0).im = 0 := by
  have d : Fixed 2 2 (state x a) := by
    simpa [show (a.im:ℂ)*I = a from Complex.ext (by simp [ha]) (by simp)] using (axis_symmetries x a.im).1
  exact (family a).real_axis x d ht

/-- With an imaginary vertical amplitude, the centre is imaginary
and the marked neighbour is real. -/
theorem imag_axis (x : ℝ) {a : ℂ} (ha : a.re = 0) {t : ℝ} (ht : 0 ≤ t) :
    let u := (PeriodicIVP.flow.value (state (x*I) a) t).val
    (u (V 0) 2).re = 0 ∧ (u target 2).im = 0 := by
  have d : Fixed 0 2 (state (x*I) a) := by
    simpa [show (a.im:ℂ)*I = a from Complex.ext (by simp [ha]) (by simp)] using (axis_symmetries x a.im).2
  exact (family a).imag_axis _ d ht

end
end APulso.Crosswind
