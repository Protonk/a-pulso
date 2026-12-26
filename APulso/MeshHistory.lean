import APulso.Mesh

/-! Relate a mesh program to any history that realizes its signed
instructions. This includes the clock and every physical-time edit. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
noncomputable section

/-- The same initial state and same signed events give the same future
answers, hence the same terminal velocity and accumulated action. -/
theorem History.events_inj {a b c : State} (w : History a b) (v : History a c)
    (h : w.events = v.events) : b = c ∧ w.action = v.action := by
  apply (w.future_eq_iff v).mp
  funext tail
  rw [← w.future_events, ← v.future_events, h]

namespace Mesh
variable {h s t : ℝ} {a b : State}

private theorem ending (p : Mesh h s) (le : s ≤ t) (small : t-s ≤ h) (P : ℝ → State)
    (w : History a b) (eq : w.events = (p.step le small).events P) :
    ∃ (x : State) (v : History a x) (live : t-s ∈ (flowPrefix x).attained),
      v.events = p.events P ∧ w.accrued = (v.coast (t-s) live).accrued ∧
      w.elapsed = v.elapsed + (t-s) ∧
      w.editedAt = ((v.coast (t-s) live).kick (stateDifference (P t) (P s))).editedAt := by
  have last : w.events = (p.events P ++ [.coast (t-s)]) ++ [.kick (stateDifference (P t) (P s))] :=
    by simpa only [events, List.append_assoc, List.singleton_append] using eq
  cases w with
  | start => simp [History.events] at last
  | coast => simp only [History.events, List.append_singleton_inj, reduceCtorEq, and_false] at last
  | kick u d =>
    rw [History.events, List.append_singleton_inj, Instruction.kick.injEq] at last
    obtain ⟨pre, rfl⟩ := last
    cases u with
    | start => simp [History.events] at pre
    | kick => simp only [History.events, List.append_singleton_inj, reduceCtorEq, and_false] at pre
    | coast v r live =>
      rw [History.events, List.append_singleton_inj, Instruction.coast.injEq] at pre
      obtain ⟨prefixEq, rfl⟩ := pre
      exact ⟨_, v, live, prefixEq, rfl, rfl, rfl⟩

/-- The last kick adds no elapsed time or accumulated action. The
coast preceding it is attained from the endpoint of the shorter mesh. -/
theorem last_cell (p : Mesh h s) (le : s ≤ t) (small : t-s ≤ h) (P : ℝ → State)
    (w : History a b) (eq : w.events = (p.step le small).events P) :
    ∃ (x : State) (v : History a x) (live : t-s ∈ (flowPrefix x).attained),
      v.events = p.events P ∧ w.accrued = (v.coast (t-s) live).accrued := by
  obtain ⟨x, v, live, prefixEq, accrual, _⟩ := p.ending le small P w eq
  exact ⟨x, v, live, prefixEq, accrual⟩

/-- The mesh and its realization implement the same convention for
edits at shared clocks, including any repeated mesh nodes. -/
theorem realized (p : Mesh h t) (P : ℝ → State) (w : History a b) (eq : w.events = p.events P) :
    w.elapsed = t ∧ ∀ (d : State) (s : ℝ), w.editedAt d s = p.edited P d s := by
  induction p generalizing b with
  | start =>
    cases w with
    | start => exact ⟨rfl, fun _ _ => rfl⟩
    | coast | kick => simp [History.events, events] at eq
  | @step s t p le small ih =>
    obtain ⟨_, v, live, prefixEq, _, elapsed, edits⟩ := p.ending le small P w eq
    obtain ⟨time, old⟩ := ih v prefixEq
    refine ⟨by rw [elapsed, time, add_sub_cancel], ?_⟩
    intro d τ
    rw [edits, History.editedAt, History.editedAt, time, edited]
    split <;> simp only [prefixEq, old, List.append_assoc, List.cons_append, List.nil_append]

end Mesh
end
end APulso
