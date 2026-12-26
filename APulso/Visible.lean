import APulso.Return

/-! Reading the physical clock and accumulated action from the public
record, even for repeated times or a cut beyond the last event. -/

namespace APulso.Modes
open Toromi Toromi.SuccessorProcedure
noncomputable section

variable {a b c : State}

theorem marks_length (w : History a b) : (marks w).length = w.events.length := by
  induction w with
  | start => rfl
  | coast w _ _ ih | kick w _ ih => simp [marks, History.events, ih]

theorem marks_prefix (w : History a b) (i : ℕ) :
    marks (w.prefixAt i).2 = (marks w).take i := by
  induction w with
  | start => simp [History.prefixAt, marks]
  | coast w _ _ ih | kick w _ ih =>
    by_cases h : i ≤ w.events.length
    · rw [History.prefixAt, if_pos h, ih, marks,
        List.take_append_of_le_length (by rwa [marks_length])]
    · rw [History.prefixAt, if_neg h, List.take_of_length_le (by
        simp only [marks, List.length_append, List.length_singleton, marks_length]
        omega)]

/-- The empty prefix is at time zero and has spent no action. -/
def readStamp (ms : List Mark) : ℝ × ℝ :=
  match ms.getLast? with
  | none => (0,0)
  | some m => (m.time,m.action)

theorem readStamp_marks (w : History a b) :
    readStamp (marks w) = (w.elapsed,w.action) := by
  cases w with
  | start => rfl
  | coast | kick => simp [marks, readStamp, mark]

theorem readStamp_take (w : History a b) (i : ℕ) :
    readStamp ((marks w).take i) = w.stamp i := by
  rw [← marks_prefix, readStamp_marks]
  rfl

variable {w : History a b} {v : History a c}

theorem visible_stamp (h : publicRecord w = publicRecord v) : w.stamp = v.stamp := by
  have same : marks w = marks v := congrArg Prod.fst h
  funext i
  rw [← readStamp_take, ← readStamp_take, same]

theorem visible (h : publicRecord w = publicRecord v) :
    b = c ∧ w.elapsed = v.elapsed ∧ ∀ i, (w.stamp i).1 = (v.stamp i).1 := by
  have same : marks w = marks v := congrArg Prod.fst h
  have probes : w.future = v.future := congrArg (fun z => z.2.2) h
  have last := congrArg readStamp same
  rw [readStamp_marks, readStamp_marks] at last
  exact ⟨((w.future_eq_iff v).mp probes).1, (Prod.mk.inj last).1,
    fun i => congrArg Prod.fst (congrFun (visible_stamp h) i)⟩

end
end APulso.Modes
