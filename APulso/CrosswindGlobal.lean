import APulso.CrosswindLaunch
import APulso.PlanarFamily

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section

open Toromi.Lifetime Toromi.SuccessorProcedure

theorem planar (a : ℂ) : Planar (state 0 a).val := by
  constructor
  · intro k hk
    apply off
    simp only [keys,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact hk rfl
  · intro k
    rw [atRow]
    unfold Launch.raw Wave.rows
    split_ifs <;> simp [Profile.launch,profile,mode,X,Z,Matrix.cons_val_two]

theorem vert (α a : ℂ) : Vertical ((state α a).val - (state 0 a).val) := by
  constructor
  · intro k hk
    simp [atRow,Launch.raw,hk]
  all_goals
    intro k
    simp only [Pi.sub_apply,atRow,add_sub_add_right_eq_sub,Launch.raw,Profile.launch]
    split_ifs <;> simp [Z]

theorem state_add (α β a : ℂ) :
    (state (α+β) a).val = (state α a).val + (state β a).val - (state 0 a).val := by
  ext k i
  simp only [Pi.sub_apply,Pi.add_apply,atRow,Launch.raw,Profile.launch,profile]
  split_ifs <;> simp [Z,mul_add] <;> fin_cases i <;> simp [Matrix.cons_val_two] <;> ring

def family (a : ℂ) : Family where
  launch x := state x a
  planar := planar a
  vert x := vert x a
  add x y := state_add x y a

theorem global (α a : ℂ) : 0 < observable (state α a) := (family a).global α

variable (α a : ℂ) {t : ℝ}

theorem live (ht : 0 ≤ t) : t ∈ (flowPrefix (state α a)).attained :=
  (family a).live α ht

theorem base (ht : 0 ≤ t) : Planar (PeriodicIVP.flow.value (state 0 a) t).val :=
  (family a).base ht

theorem vertical (ht : 0 ≤ t) :
    Vertical ((PeriodicIVP.flow.value (state α a) t).val -
      (PeriodicIVP.flow.value (state 0 a) t).val) :=
  (family a).vertical α ht

end
end APulso.Crosswind
