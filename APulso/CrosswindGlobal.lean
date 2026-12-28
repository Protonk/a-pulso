import APulso.CrosswindLaunch
import APulso.PlanarCoast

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

theorem global (α a : ℂ) : 0 < observable (state α a) := by
  apply observable_pos_of_planar (planar a)
  · exact (observable_pos_iff_global _).mpr (planar a).global
  · exact vert α a

variable (α a : ℂ) {t : ℝ}

theorem live (ht : 0 ≤ t) : t ∈ (flowPrefix (state α a)).attained :=
  (exactWeight _).global_of_pos (global α a) t ht

theorem base (ht : 0 ≤ t) : Planar (PeriodicIVP.flow.value (state 0 a) t).val :=
  (planar a).coast (live 0 a ht) t (Set.right_mem_Icc.mpr ht)

theorem vertical (ht : 0 ≤ t) :
    Vertical ((PeriodicIVP.flow.value (state α a) t).val -
      (PeriodicIVP.flow.value (state 0 a) t).val) := by
  have plane := (planar a).coast (live 0 a ht)
  exact (Arc.of_coast (live α a ht)).vertical_difference (Arc.of_coast (live 0 a ht))
    (fun x hx => (plane x hx).plane)
    (fun _ _ => by rw [sub_zero]; exact Vertical.zero)
    (by rw [PeriodicIVP.flow.initial,PeriodicIVP.flow.initial]; exact vert α a)
    t (Set.right_mem_Icc.mpr ht)

end
end APulso.Crosswind
