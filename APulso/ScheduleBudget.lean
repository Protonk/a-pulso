import APulso.Insertion

/-! Before any durations have been attained, the undiscounted sum
of kick sizes gives one sufficient budget for the whole schedule. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section

def Instruction.kickSize : Instruction → ℝ
  | .kick d => minusOne d.val
  | .coast _ => 0

/-- The orders of the operations and all zero-length pieces are preserved. -/
theorem History.extend_of_budget {a b : State} (w : History a b) (cs : List Instruction)
    (times : ∀ t, .coast t ∈ cs → 0 ≤ t)
    (budget : 3 * (w.kickMass + (cs.map Instruction.kickSize).sum) < observable a) :
    ∃ u, ∃ v : History a u, v.events = w.events ++ cs ∧
      v.kickMass = w.kickMass + (cs.map Instruction.kickSize).sum := by
  induction cs generalizing b with
  | nil => exact ⟨b, w, by simp⟩
  | cons c cs ih =>
    have rest : ∀ t, .coast t ∈ cs → 0 ≤ t :=
      fun t ht => times t (List.mem_cons_of_mem _ ht)
    rw [List.map_cons, List.sum_cons] at budget ⊢
    cases c with
    | kick d =>
      simpa only [History.events, History.kickMass, List.append_assoc, List.singleton_append,
        Instruction.kickSize, add_assoc] using
        ih (w.kick d) rest (by simpa only [History.kickMass, Instruction.kickSize,
          add_assoc] using budget)
    | coast t =>
      have nn : 0 ≤ (cs.map Instruction.kickSize).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨op, _, rfl⟩ := List.mem_map.mp hx
        cases op with
        | kick d => exact minusOne_nonneg _
        | coast _ => exact le_rfl
      simp only [Instruction.kickSize, zero_add] at budget ⊢
      have cheap : w.cost < observable a := by
        linarith only [w.cost_le_kickMass, budget, nn]
      have live : t ∈ (flowPrefix b).attained :=
        ⟨times t List.mem_cons_self, by simp [before, (w.switchOff cheap).1]⟩
      simpa only [History.events, History.kickMass, List.append_assoc, List.singleton_append] using
        ih (w.coast t live) rest budget

/-- A strict raw budget secures the entire list and its final reserve. -/
theorem schedule_of_budget (a : State) (cs : List Instruction)
    (times : ∀ t, .coast t ∈ cs → 0 ≤ t)
    (budget : 3 * (cs.map Instruction.kickSize).sum < observable a) :
    ∃ b, ∃ w : History a b, w.events = cs ∧
      observable a - 3 * (cs.map Instruction.kickSize).sum ≤ w.reading := by
  obtain ⟨b, w, eq, mass⟩ := (History.start (a := a)).extend_of_budget cs times
    (by simpa only [History.kickMass, zero_add] using budget)
  simp only [History.events, List.nil_append, History.kickMass, zero_add] at eq mass
  refine ⟨b, w, eq, ?_⟩
  unfold History.reading
  linarith only [mass, w.cost_le_kickMass, (abs_le.mp w.bound).1]

end
end APulso
