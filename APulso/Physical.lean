import APulso.Refine
import APulso.WindowMemory

/-! A late question can specify an arbitrary physical time. Finitely
many candidate times can be marked by subdivision. The finite alphabet
then gives one message valid for all times simultaneously. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
open Modes (Ball)
noncomputable section
variable {a b d : State} {T r m Δ ε t : ℝ}

/-- If every message failed, one bad question per message would be
a finite list for which no message worked. -/
theorem message_of_finite_tests {M I : Type*} [Fintype M] (P : M → I → Prop)
    (finite : ∀ s : Finset I, ∃ msg, ∀ i ∈ s, P msg i) : ∃ msg, ∀ i, P msg i := by
  classical
  by_contra! bad
  choose i fails using bad
  obtain ⟨msg, ok⟩ := finite (Finset.univ.image i)
  exact fails msg (ok (i msg) (Finset.mem_image_of_mem i (Finset.mem_univ _)))

theorem fresh_eq_of_replies {cs ds : List Instruction} (hm : 0 < m)
    (floor : m ≤ payoff ds a)
    (same : ∀ tail, payoff (cs ++ tail) a = payoff (ds ++ tail) a) :
    m ≤ payoff cs a ∧ fresh cs a = fresh ds a := by
  have eq : payoff cs a = payoff ds a := by simpa using same []
  have lower := floor.trans_eq eq.symm
  refine ⟨lower,?_⟩
  have gap := fresh_gap (E := 0) hm lower (hm.trans_le floor) zero_le_one
    (fun tail => by rw [same,one_mul,sub_self,abs_zero])
  rw [mul_zero] at gap
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right gap hm) (abs_nonneg _)))

namespace History

/-- Physical insertion at a mark gives the same fresh reading even
when several instructions share that mark's clock. -/
theorem room.fresh_at_stamp {w : History a b} (r : w.room d m) (hm : 0 < m) (i : ℕ) :
    fresh (w.editedAt d (w.stamp i).1) a = fresh (w.edited d i) a :=
  (fresh_eq_of_replies hm (r.inserted_floor i) (w.payoff_editedAt_stamp d i)).2

/-- At the horizon the known endpoint suffices, with no message. -/
theorem room.fresh_at_end {w : History a b} (r : w.room d m) (hm : 0 < m) :
    fresh (w.editedAt d w.elapsed) a = observable (addKick b d) := by
  have h := r.fresh_at_stamp hm w.events.length
  rw [stamp_last w le_rfl,edited_last w d le_rfl,w.fresh_events,fresh_kick,fresh_nil] at h
  exact h

/-- One refinement handles any finite collection of physical clocks.
At each of those clocks, all admissible interventions agree with
their numbered versions, with the same positive payoff floor. -/
theorem refine_answers (w : History a b) (s : Finset ℝ) :
    ∃ v : History a b, v.elapsed = w.elapsed ∧ v.reading = w.reading ∧ v.accrued = w.accrued ∧
      ∀ t ∈ s, 0 ≤ t → t ≤ w.elapsed → ∃ i, (v.stamp i).1 = t ∧
        ∀ {d : State} {m : ℝ}, 0 < m → w.room d m →
          m ≤ payoff (w.editedAt d t) a ∧
          fresh (w.editedAt d t) a = fresh (v.edited d i) a := by
  obtain ⟨v,time,spent,trace,marks,tests⟩ := w.refine_times s
  have eq : v.reading = w.reading := by rw [reading,reading,weight,weight,spent]
  refine ⟨v,time,eq,trace,?_⟩
  intro t mem lo hi
  obtain ⟨i,stamp⟩ := marks t mem lo hi
  refine ⟨i,stamp,?_⟩
  intro d m hm r
  have room' : v.room d m := by rwa [room,eq]
  apply fresh_eq_of_replies hm (room'.inserted_floor i)
  intro cs
  rw [← tests t lo hi, ← stamp, payoff_editedAt_stamp]

/-- The actual edited path reaches the endpoint at any admissible clock. -/
theorem room.attainedAt {w : History a b} (r : w.room d m) (hm : 0 < m)
    (ht : t ∈ Set.Icc 0 w.elapsed) :
    m ≤ payoff (w.editedAt d t) a ∧
    (start (a := a)).future (w.editedAt d t) = some (payoff (w.editedAt d t) a) := by
  obtain ⟨_,_,_,_,marks⟩ := w.refine_answers {t}
  obtain ⟨_,_,ok⟩ := marks t (Finset.mem_singleton_self _) ht.1 ht.2
  have floor := (ok hm r).1
  exact ⟨floor,start_future_of_pos _ (hm.trans_le floor)⟩

end History

/-- The same width and the same reader serve physical times that were
never marked in the original history. -/
theorem physical_reader (T r : ℝ) (hm : 0 < m) (he : 0 < ε) (hΔ : 0 < Δ) :
    ∃ n : ℕ, ∀ a : State,
      ∃ (read : (Fin n → Bool) → Ball r → ℝ → ℝ → State → ℝ), StableReader read ∧
        ∀ x : WindowRun a T r m Δ (actionCeiling m ε), ∃ msg, ∀ t ∈ Set.Icc 0 x.history.elapsed,
          ∀ d, |read msg d t x.history.elapsed x.endpoint -
            fresh (x.history.editedAt d.val t) a| ≤ ε := by
  obtain ⟨n,scheme⟩ := window_reader T r hm he hΔ
  refine ⟨n, fun a => ?_⟩
  obtain ⟨read,stable,works⟩ := scheme a
  refine ⟨read,stable,fun x => ?_⟩
  apply message_of_finite_tests
  intro s
  obtain ⟨v,time,eq,trace,marks⟩ := x.history.refine_answers s
  have window : v.Window Δ (actionCeiling m ε) := by
    rw [History.Window,time,trace]
    exact x.window
  obtain ⟨msg,ok⟩ := works ⟨_,v,time.trans_le x.duration,x.reserve.trans_eq eq.symm,window⟩
  refine ⟨msg,?_⟩
  intro t mem ht d
  obtain ⟨i,stamp,agree⟩ := marks t mem ht.1 ht.2
  rw [(agree hm (x.room d)).2, ← time, ← stamp]
  exact ok d i

end
end APulso
