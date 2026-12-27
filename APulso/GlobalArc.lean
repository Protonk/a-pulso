import APulso.Disturbance

/-! Each finite interval can have its own witness. With the force
fixed, uniqueness makes all these witnesses restrictions of one run. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.SuccessorProcedure Toromi.PeriodicStability Set Filter

/-- One path on the half-line. No control is requested before time zero. -/
def GlobalArc (u : ℝ → State) (f : ℝ → Coeffs) : Prop :=
  ∀ H : ℝ, 0 ≤ H → Arc u f 0 H

theorem globalArc_of_prefixes {f : ℝ → Coeffs} {a : State}
    (every : ∀ H : ℝ, 0 ≤ H → ∃ v : ℝ → State, v 0 = a ∧ Arc v f 0 H) :
    ∃ u : ℝ → State, u 0 = a ∧ GlobalArc u f := by
  let : Nonempty State := ⟨a⟩
  choose! v init live using every
  let u (x : ℝ) := v x x
  refine ⟨u, init 0 le_rfl, ?_⟩
  intro H hH
  have same : EqOn u (v H) (Icc 0 H) := by
    intro t ht
    exact (live t ht.1).unique ((live H hH).restrict le_rfl ht.2)
      ((init t ht.1).trans (init H hH).symm) (right_mem_Icc.mpr ht.1)
  refine ⟨(live H hH).regular.congr (fun x hx => congrArg hilbert3 (same hx)), ?_⟩
  intro x hx k
  rw [same (Ico_subset_Icc_self hx)]
  apply ((live H hH).equation x hx k).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [Icc_mem_nhdsGE_of_mem hx] with y hy
  rw [same hy]

end APulso
