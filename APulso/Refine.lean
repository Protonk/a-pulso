import APulso.Subdivide

/-! Refine a single attained history at finitely many physical times.
A refinement keeps the action at every clock and all subsequent tests
after insertion. Endpoint types are preserved by exact flow restart. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
variable {a b c : State}

/-- A clock already appearing at an instruction boundary. -/
private def marked : {b : State} → History a b → ℝ → Prop
  | _, .start, t => 0 = t
  | _, .kick w _, t => marked w t
  | _, .coast w h _, t => marked w t ∨ w.elapsed + h = t

private theorem marked_stamp (w : History a b) {t : ℝ} (ht : marked w t) :
    ∃ i ≤ w.events.length, (w.stamp i).1 = t := by
  induction w with
  | start => exact ⟨0, le_rfl, ht⟩
  | kick w e ih =>
    obtain ⟨i, hi, eq⟩ := ih ht
    refine ⟨i, by simp [events]; omega, ?_⟩
    rw [stamp, prefixAt, if_pos hi]
    exact eq
  | coast w h live ih =>
    rw [marked] at ht
    rcases ht with prev | last
    · obtain ⟨i, hi, eq⟩ := ih prev
      refine ⟨i, by simp [events]; omega, ?_⟩
      rw [stamp, prefixAt, if_pos hi]
      exact eq
    · exact ⟨_, le_rfl, by rw [stamp_last _ le_rfl]; exact last⟩

private structure Refines (v : History a c) (w : History a b) : Prop where
  time : v.elapsed = w.elapsed
  spent : v.action = w.action
  trace : v.accrued = w.accrued
  keep : ∀ t, marked w t → marked v t
  tests : ∀ t, 0 ≤ t → t ≤ w.elapsed → ∀ d tail,
    payoff (v.editedAt d t ++ tail) a = payoff (w.editedAt d t ++ tail) a

namespace Refines
variable {v w u : History a b}

private theorem refl (w : History a b) : Refines w w :=
  ⟨rfl, rfl, rfl, fun _ => id, fun _ _ _ _ _ => rfl⟩

private theorem trans (left : Refines u v) (right : Refines v w) : Refines u w := by
  refine ⟨left.time.trans right.time, left.spent.trans right.spent,
    left.trace.trans right.trace, fun t h => left.keep t (right.keep t h), ?_⟩
  intro t lo hi d tail
  exact (left.tests t lo (hi.trans_eq right.time.symm) d tail).trans
    (right.tests t lo hi d tail)

private theorem kick (r : Refines v w) (e : State) : Refines (v.kick e) (w.kick e) := by
  refine ⟨r.time, r.spent, r.trace, r.keep, ?_⟩
  intro t lo hi d tail
  simp only [editedAt, List.append_assoc]
  exact r.tests t lo hi _ _

private theorem coast (r : Refines v w) (h : ℝ) (live : h ∈ (flowPrefix b).attained) :
    Refines (v.coast h live) (w.coast h live) := by
  refine ⟨congrArg (· + h) r.time, congrArg (· + _) r.spent, ?_, ?_, ?_⟩
  · funext t
    rw [accrued, accrued, r.time, r.trace, r.spent]
  · intro t ht
    rw [marked, r.time]
    exact Or.imp_left (r.keep t) ht
  · intro t lo _ d tail
    simp only [editedAt, r.time]
    split <;> rw [List.append_assoc, List.append_assoc]
    next hi => exact r.tests t lo hi _ _
    next => rw [payoff_events, payoff_events, weight, weight, r.spent]

end Refines

/-- Relabel the refined endpoint using equality of actual states. -/
private theorem at_endpoint {w : History a b} (v : History a c) (e : c = b) {t : ℝ}
    (r : Refines v w) (cut : marked v t) :
    ∃ u : History a b, Refines u w ∧ marked u t := by
  subst c
  exact ⟨v, r, cut⟩

private theorem split_last (w : History a b) {h x : ℝ} (live : h ∈ (flowPrefix b).attained)
    (lo : 0 ≤ x) (hi : x ≤ h) :
    ∃ u : History a (PeriodicIVP.flow.value b h),
      Refines u (w.coast h live) ∧ marked u (w.elapsed + x) := by
  let y := h - x
  have sum : x + y = h := add_sub_cancel _ _
  obtain ⟨left, right, endpoint, cost⟩ :=
    split_coast b lo (show 0 ≤ y from sub_nonneg.mpr hi) (by rwa [sum])
  rw [sum] at endpoint cost
  obtain ⟨ac, pay⟩ := w.subdivide_coast live left right sum
  apply at_endpoint ((w.coast x left).coast y right) endpoint
  · refine ⟨?_, ?_, ac, ?_, pay⟩
    · simp only [elapsed, add_assoc, sum]
    · simp only [action, add_assoc, cost]
    · intro t ht
      simp only [marked, elapsed, add_assoc, sum] at ht ⊢
      exact ht.imp_left Or.inl
  · exact Or.inl (Or.inr rfl)

/-- Refine the unique positive coast needed to expose a new time. -/
private theorem refine_one (w : History a b) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ w.elapsed) :
    ∃ v : History a b, Refines v w ∧ marked v t := by
  induction w with
  | start => exact ⟨_, Refines.refl _, le_antisymm lo hi⟩
  | kick w e ih =>
    obtain ⟨v, r, cut⟩ := ih hi
    exact ⟨_, r.kick e, cut⟩
  | coast w h live ih =>
    by_cases early : t ≤ w.elapsed
    · obtain ⟨v, r, cut⟩ := ih early
      exact ⟨_, r.coast h live, Or.inl cut⟩
    rw [elapsed] at hi
    simpa only [add_sub_cancel] using
      split_last w live (show 0 ≤ t - w.elapsed by linarith) (by linarith)

/-- Expose every requested clock in the recorded interval as a numbered
cut. The refined history ends at the same state, retains the full action
profile and gives the same discounted continuation tests after insertion
at *every* clock, including those outside the requested finite set. -/
theorem refine_times (w : History a b) (s : Finset ℝ) :
    ∃ v : History a b, v.elapsed = w.elapsed ∧ v.action = w.action ∧
      v.accrued = w.accrued ∧
      (∀ t ∈ s, 0 ≤ t → t ≤ w.elapsed → ∃ i, (v.stamp i).1 = t) ∧
      ∀ t, 0 ≤ t → t ≤ w.elapsed → ∀ d tail,
        payoff (v.editedAt d t ++ tail) a = payoff (w.editedAt d t ++ tail) a := by
  suffices cuts : ∃ v : History a b, Refines v w ∧
      ∀ t ∈ s, 0 ≤ t → t ≤ w.elapsed → marked v t by
    obtain ⟨v, r, all⟩ := cuts
    refine ⟨v, r.time, r.spent, r.trace, ?_, r.tests⟩
    intro t mem lo hi
    obtain ⟨i, _, eq⟩ := marked_stamp v (all t mem lo hi)
    exact ⟨i, eq⟩
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w, Refines.refl w, by simp⟩
  | @insert t s _ ih =>
    obtain ⟨v, r, old⟩ := ih
    by_cases inside : 0 ≤ t ∧ t ≤ w.elapsed
    · obtain ⟨u, next, cut⟩ := refine_one v inside.1 (inside.2.trans_eq r.time.symm)
      refine ⟨u, next.trans r, ?_⟩
      intro x mem lo hi
      rcases Finset.mem_insert.mp mem with rfl | prev
      · exact cut
      · exact next.keep x (old x prev lo hi)
    · refine ⟨v, r, ?_⟩
      intro x mem lo hi
      exact old x ((Finset.mem_insert.mp mem).resolve_left
        (fun eq => inside (eq ▸ And.intro lo hi))) lo hi

end APulso.History
