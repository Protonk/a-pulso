import APulso.Terminal
import APulso.ClockGap
import APulso.Visible

/-! A short return can finish at a prescribed horizon. Put the unused
time first, while the fluid is still. This translates every later mark
and preserves both future replies and the edited fresh reading. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Real
noncomputable section

variable {a b : State} {s H r ε : ℝ}

def shiftMark (s : ℝ) (m : Mark) : Mark := {m with time := s + m.time}

def restMark (s : ℝ) : Mark := ⟨s, none, 0, 0, 1, 0, 0⟩

/-- Insert a single resting coast at the head of a history from rest. -/
structure AfterRest (s : ℝ) (w : History still a) (v : History still b) : Prop where
  events : v.events = .coast s :: w.events
  elapsed : v.elapsed = s + w.elapsed
  mass : v.kickMass = w.kickMass
  impulse : v.impulse = w.impulse
  action : v.action = w.action
  sum : ∀ f, v.kickSum f = w.kickSum f
  rows : marks v = restMark s :: (marks w).map (shiftMark s)

theorem after_rest (hs : 0 ≤ s) (w : History still a) :
    ∃ v : History still a, AfterRest s w v := by
  induction w with
  | start =>
    obtain ⟨live,eq,zero⟩ := still_coast hs
    have h : ∃ v : History still (PeriodicIVP.flow.value still s), AfterRest s .start v := by
      refine ⟨.coast .start s live, ?_⟩
      constructor <;> simp [History.events,History.elapsed,History.kickMass,History.impulse,
        History.action,History.kickSum,marks,mark,restMark,History.cost,zero,eq,still_G,
        still_val,minusOne,negativeRow,wiener]
    rwa [eq] at h
  | coast w t ht ih =>
    obtain ⟨v,p⟩ := ih
    refine ⟨v.coast t ht, ?_⟩
    constructor <;> simp [History.events,History.elapsed,History.kickMass,History.impulse,
      History.action,History.kickSum,marks,mark,shiftMark,History.cost,p.events,p.elapsed,
      p.mass,p.impulse,p.action,p.sum,p.rows,add_assoc]
  | kick w d ih =>
    obtain ⟨v,p⟩ := ih
    refine ⟨v.kick d, ?_⟩
    constructor <;> simp [History.events,History.elapsed,History.kickMass,History.impulse,
      History.action,History.kickSum,marks,mark,shiftMark,History.cost,History.weight,
      p.events,p.elapsed,p.mass,p.impulse,p.action,p.sum,p.rows]

variable {w v : History still a}

theorem AfterRest.fresh (p : AfterRest s w v) (hs : 0 ≤ s) (d : State) (i : ℕ) :
    APulso.fresh (v.edited d (i+1)) still = APulso.fresh (w.edited d i) still := by
  obtain ⟨live,eq,_⟩ := still_coast hs
  simp only [History.edited,p.events,List.take_succ_cons,List.drop_succ_cons,
    List.cons_append,fresh_coast_of_live _ _ live,eq]

theorem AfterRest.record {x y : History still a} (p : AfterRest s w v) (q : AfterRest s x y)
    (same : publicRecord w = publicRecord x) : publicRecord v = publicRecord y := by
  have ms : marks w = marks x := congrArg Prod.fst same
  have act := congrArg readStamp ms
  rw [readStamp_marks,readStamp_marks] at act
  refine Prod.ext (p.rows.trans ?_) (Prod.ext ?_ ?_)
  · rw [ms]
    exact q.rows.symm
  · exact p.impulse.trans ((congrArg (fun z => z.2.1) same).trans q.impulse.symm)
  · exact (v.future_eq_iff y).mpr ⟨rfl,p.action.trans ((Prod.mk.inj act).2.trans q.action.symm)⟩

/-- Three kicks at H−2h, H−h and H. The initial wait is a visible
operation, so the cut just after the second kick is now cut four. -/
def ReturnsAt (H : ℝ) := {v : History still still //
  v.elapsed = H ∧ v.kickMass ≤ 1/4 ∧ v.impulse = 0 ∧
  ∃ (s h : ℝ) (x y z : State), 0 ≤ s ∧ 0 < h ∧
    v.events = [.coast s, .kick x, .coast h, .kick y, .coast h, .kick z]}

theorem finish_at (w : Returns H) :
    ∃ v : ReturnsAt H, AfterRest (H - w.val.elapsed) w.val v.val := by
  have hs := sub_nonneg.mpr w.property.1
  obtain ⟨v,p⟩ := after_rest hs w.val
  obtain ⟨x,y,z,h,hh,list⟩ := w.property.2.2.2
  exact ⟨⟨v,p.elapsed.trans (sub_add_cancel _ _),p.mass.trans_le w.property.2.1,
    p.impulse.trans w.property.2.2.1,_,h,x,y,z,hs,hh,by rw [p.events,list]⟩,p⟩

/-- Even when the horizon is fixed in advance and the reader receives
the translated public record, no finite width works at this accuracy. -/
theorem no_fresh_memory_at (ht : 0 < H) (hr : 0 < r) (small : r ≤ 1/24)
    (gap : 2*ε < 1 - exp (-((r/128)^2)/2)) (b : ℕ) :
    ¬ ApproxWithBits (fun v : ReturnsAt H => publicRecord v.val)
      (fun v (d : Ball r) => APulso.fresh (v.val.edited d.val 4) still) ε b := by
  intro scheme
  choose pad hp using fun w : Returns H => finish_at w
  obtain ⟨send,close⟩ := (approxWithBits_iff _ _ _ _).mp scheme
  apply no_fresh_memory ht hr small gap b
  apply (approxWithBits_iff _ _ _ _).mpr
  refine ⟨send ∘ pad,fun w x same msg d => ?_⟩
  have p := hp w
  have q := hp x
  have time := (visible same).2.1
  have eq : publicRecord (pad w).val = publicRecord (pad x).val := by
    rw [time] at p
    exact p.record q same
  rw [← p.fresh (sub_nonneg.mpr w.property.1) _ 3,← q.fresh (sub_nonneg.mpr x.property.1) _ 3]
  exact close _ _ eq msg d

end
end APulso.Modes
