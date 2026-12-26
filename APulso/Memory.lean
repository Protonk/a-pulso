import APulso.Archive
import APulso.Loops
import APulso.Observation

/-! An exact cost for retrospective questions. One message must serve
every single-slot choice learned after the signed schedule is lost. -/

namespace APulso.Loops
open APulso.Replay APulso.Shear
noncomputable section

variable {n N : ℕ} (h : 0 < N)

/-- Ordinary observation, strengthened by *every* future switch-off test. -/
def observed (s : Fin n → Bool) := record h (book s) (book_valid s)

theorem observed_eq (s t : Fin n → Bool) : observed h s = observed h t := by
  have f : (execute h (book s) (book_valid s)).future =
      (execute h (book t) (book_valid t)).future := by
    apply (History.future_eq_iff _ _).mpr
    rw [execute_action, execute_action, book_frame s t]
    exact ⟨rfl, rfl⟩
  simp only [observed, record, f, book_trace s t, execute_impulse, book_net]

/-- Every pair of distinct sign choices has a separating late query. -/
theorem questions_injective {z : ℝ} (hz : z ≠ 0) :
    Function.Injective (fun s : Fin n → Bool => question rest z (book s)) := by
  intro s t eq
  apply book_injective
  exact eq_of_questions rest hz (book_valid s) (book_valid t)
    (book_separated s) (book_separated t) (book_trace s t) eq

/-- Fix the extra kick before encoding. After the schedule has been erased,
the receiver is asked for the change in terminal loss at one named slot.
Even with all future answers supplied for free, n extra bits are necessary
and sufficient on the n-loop family. -/
theorem bits_iff {z : ℝ} (hz : z ≠ 0) (n b : ℕ) :
    WithBits (observed h (n := n)) (fun s => question rest z (book s)) b ↔ n ≤ b :=
  withBits_iff (observed_eq h) (questions_injective hz)

theorem book_cost (s : Fin n → Bool) :
    (execute h (book s) (book_valid s)).cost ≤ 3/4 := by
  apply History.cost_le_kickMass _ |>.trans
  rw [execute_kickMass]
  exact book_price s

/-- Small nonzero probes suffice. The original and all edited trials can
share a strict budget independently of the number of hidden signs. -/
theorem replay_cost (s : Fin n → Bool) (i : ℕ) (z : ℝ) :
    (execute h _ (insertAfter_valid (book_valid s) i z)).cost ≤ 3/4 + 3 * |z| := by
  have bound : 3 * (((book s).take (i+1) ++ (book s).drop (i+1)).map
      (fun c => |c.d|)).sum ≤ 3/4 := by
    rw [List.take_append_drop]
    exact book_price s
  apply History.cost_le_kickMass _ |>.trans
  rw [execute_kickMass, insertAfter]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at bound ⊢
  linarith only [bound]

end
end APulso.Loops
