import APulso.LossArc
import APulso.VerticalReading
import APulso.ForcedValue

/-! A known sequence of coasts and translations can be read backwards from
an attained terminal state. A prescribed force also permits recovery from
a full table of discounted terminal probes. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Set
noncomputable section

theorem coast_injective {a b : State} {t : ℝ}
    (ha : t ∈ (flowPrefix a).attained) (hb : t ∈ (flowPrefix b).attained)
    (same : PeriodicIVP.flow.value a t = PeriodicIVP.flow.value b t) : a = b := by
  simpa only [PeriodicIVP.flow.initial] using
    (Arc.of_coast ha).backward_unique (Arc.of_coast hb) ha.1 same (left_mem_Icc.mpr ha.1)

/-- The signed increments and durations suffice. The actions of the two
histories need not be given to the observer. -/
theorem History.events_backward {a b a' b' : State} (w : History a b) (v : History a' b')
    (same : w.events = v.events) (terminal : b = b') : a = a' := by
  induction w generalizing b' with
  | start =>
    cases v with
    | start => exact terminal
    | coast => simp [History.events] at same
    | kick => simp [History.events] at same
  | coast w t live ih =>
    cases v with
    | start => simp [History.events] at same
    | kick => simp only [History.events, List.append_singleton_inj, reduceCtorEq, and_false] at same
    | coast x r hx =>
      rw [History.events, History.events, List.append_singleton_inj, Instruction.coast.injEq] at same
      obtain ⟨pre, rfl⟩ := same
      exact ih x pre (coast_injective live hx terminal)
  | kick w d ih =>
    cases v with
    | start => simp [History.events] at same
    | coast => simp only [History.events, List.append_singleton_inj, reduceCtorEq, and_false] at same
    | kick x r =>
      rw [History.events, History.events, List.append_singleton_inj, Instruction.kick.injEq] at same
      obtain ⟨pre, rfl⟩ := same
      exact ih x pre (Subtype.ext (add_right_cancel (congrArg Subtype.val terminal)))

/-- For a prescribed force and attained horizon, equality of all
discounted terminal single-kick replies identifies the entire past arc. -/
theorem Arc.probes_iff {u v g : ℝ → State} {s t : ℝ}
    (hu : Arc u (fun x => (g x).val) s t) (hv : Arc v (fun x => (g x).val) s t)
    (st : s ≤ t) :
    (∀ d, forcedValue g s t (payoff [.kick d]) (u s) =
       forcedValue g s t (payoff [.kick d]) (v s)) ↔ EqOn u v (Icc s t) := by
  constructor
  · intro h
    have table : (fun d => forcedValue g s t (payoff [.kick d]) (u s)) =
        (fun d => forcedValue g s t (payoff [.kick d]) (v s)) := funext h
    have p := forcedValue_peak g st (u s)
    rw [table] at p
    have same := p.unique (forcedValue_peak g st (v s))
    have top := (hu.peak_iff st rfl (cancel (u t))).mpr rfl
    rw [h, same] at top
    have eq := (hv.peak_iff st rfl _).mp top
    apply hu.backward_unique hv st
    apply Subtype.ext
    simpa only [cancel_val, neg_inj] using congrArg Subtype.val eq
  · intro h d
    rw [h (left_mem_Icc.mpr st)]

end
end APulso
