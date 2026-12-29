import APulso.ArcResponse
import APulso.Continuation

/-! The original flow provides a sufficient condition for every replay
in a ball. Only the action after the intervention enters its radius. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set
noncomputable section

variable {u v w g : ℝ → State} {f : ℝ → Coeffs} {s t τ H r : ℝ}

theorem Arc.weight_prefix (hu : Arc u f s H) (ht : t ∈ Icc s H) :
    arcWeight u s H ≤ arcWeight u s t := by
  rw [← hu.weight_mul le_rfl ht.1 ht.2 le_rfl]
  exact mul_le_of_le_one_right (arcWeight_pos _ _ _).le (arcWeight_le_one _ ht.2)

theorem Arc.weight_suffix (hu : Arc u f s H) (ht : t ∈ Icc s H) :
    arcWeight u s H ≤ arcWeight u t H := by
  rw [← hu.weight_mul le_rfl ht.1 ht.2 le_rfl]
  exact mul_le_of_le_one_left (arcWeight_pos _ _ _).le (arcWeight_le_one _ ht.1)

/-- Any initial state in the indicated neighborhood can follow the
same force through H. No hypothesis on the terminal G is used. -/
theorem Arc.nearby (hu : Arc u (fun x => (g x).val) τ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (hτ : τ ∈ Icc 0 H)
    (a : State) (small : 3 * minusOne (a.val - (u τ).val) < arcWeight u τ H) :
    ∃ v : ℝ → State, v τ = a ∧ Arc v (fun x => (g x).val) τ H := by
  apply forced_of_discount hτ cg a (sub_pos.mpr small)
  intro t ht v init hv
  have e := (hu.restrict le_rfl ht.2).weight_lower hv ht.1
  rw [init] at e
  exact (sub_le_sub (hu.weight_prefix ht) le_rfl).trans e

/-- Replay a prescribed intervention on the original flow. The suffix
discount alone determines the certified ball of kicks. -/
theorem Arc.replay (hu : Arc u (fun x => (g x).val) 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (hτ : τ ∈ Icc 0 H)
    (d : State) (small : 3 * minusOne d.val < arcWeight u τ H) :
    ∃ v : ℝ → State, v τ = addKick (u τ) d ∧ Arc v (fun x => (g x).val) τ H := by
  apply (hu.restrict hτ.1 le_rfl).nearby cg hτ
  simpa only [addKick,add_sub_cancel_left] using small

/-- One kick on the same force. Keep the edited run and the comparison
at every date, both on the original suffix clock. -/
theorem Arc.replay_compare (hu : Arc u (fun x => (g x).val) 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (hτ : τ ∈ Icc 0 H)
    (d : State) (small : 3 * minusOne d.val < arcWeight u τ H) :
    ∃ v : ℝ → State, v τ = addKick (u τ) d ∧ Arc v (fun x => (g x).val) τ H ∧
      ∀ t ∈ Icc τ H,
        |arcWeight v τ t - arcWeight u τ t| +
          3 * arcWeight u τ t * minusOne ((v t).val - (u t).val) ≤ 3 * minusOne d.val := by
  obtain ⟨v,init,hv⟩ := hu.replay cg hτ d small
  have orig := hu.restrict hτ.1 le_rfl
  have e : (v τ).val - (u τ).val = d.val := by rw [init]; exact add_sub_cancel_left _ _
  refine ⟨v,init,hv,?_⟩
  intro t ht
  have cmp := (orig.restrict le_rfl ht.2).compare (hv.restrict le_rfl ht.2) ht.1
    (by rw [e]; exact small.trans_le (orig.weight_prefix ht))
  rw [e] at cmp
  exact cmp

/-- The disturbance exists on the entire suffix, with a bound at
each intermediate time. Its equation refers only to the original path. -/
theorem Arc.response (hu : Arc u (fun x => (g x).val) 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (hτ : τ ∈ Icc 0 H)
    (d : State) (small : 3 * minusOne d.val < arcWeight u τ H) :
    ∃ w : ℝ → State, w τ = d ∧ Disturbance u w τ H ∧
      ∀ t ∈ Icc τ H,
        |arcWeight (fun x => addKick (u x) (w x)) τ t - arcWeight u τ t| +
          3 * arcWeight u τ t * minusOne (w t).val ≤ 3 * minusOne d.val := by
  obtain ⟨v,init,hv,cmp⟩ := hu.replay_compare cg hτ d small
  have orig := hu.restrict hτ.1 le_rfl
  have e : (v τ).val - (u τ).val = d.val := by rw [init]; exact add_sub_cancel_left _ _
  refine ⟨fun x => stateDifference (v x) (u x), Subtype.ext e, orig.disturbance hv, ?_⟩
  intro t ht
  have eq : (fun x => addKick (u x) (stateDifference (v x) (u x))) = v :=
    funext fun _ => Subtype.ext (add_sub_cancel _ _)
  rw [eq]
  exact cmp t ht

theorem Disturbance.unique (hu : Arc u f s t) (hv : Disturbance u v s t)
    (hw : Disturbance u w s t) (init : v s = w s) : EqOn v w (Icc s t) := by
  have agree := (hv.arc hu).unique (hw.arc hu) (by rw [init])
  intro x hx
  exact Subtype.ext (add_left_cancel (congrArg Subtype.val (agree hx) :
    (u x).val + (v x).val = (u x).val + (w x).val))

end
end APulso
