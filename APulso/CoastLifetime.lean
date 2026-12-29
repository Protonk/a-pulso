import APulso.CoastSign
import APulso.PhaseWords
import APulso.ShearInput

/-! A global unforced coast attains every nonnegative time.
For one date, `Arc.of_coast (live_of_pos h ht)` takes a positive
observable directly to the row equations on the attained interval. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure

variable {v : State} {t : ℝ}

theorem live_of_limit_none (h : PeriodicIVP.flow.limit v = none) (ht : 0 ≤ t) :
    t ∈ (flowPrefix v).attained :=
  ⟨ht, by simp [before, h]⟩

theorem live_of_pos (h : 0 < observable v) (ht : 0 ≤ t) :
    t ∈ (flowPrefix v).attained :=
  live_of_limit_none ((observable_pos_iff_global v).mp h) ht

/-- A finite limit would have to be attained at the limit itself. -/
theorem SlowMode.global_iff_limit_none (v : State) :
    SlowMode.Global v ↔ PeriodicIVP.flow.limit v = none := by
  refine ⟨fun live => ?_, fun h _ ht => live_of_limit_none h ht⟩
  cases h : PeriodicIVP.flow.limit v with
  | none => rfl
  | some m =>
    have hm := (flowPrefix v).zero_mem.2 m h
    exact (lt_irrefl m ((live m hm.le).2 m h)).elim

theorem SlowMode.global_iff_observable_pos (v : State) :
    SlowMode.Global v ↔ 0 < observable v :=
  (SlowMode.global_iff_limit_none v).trans (observable_pos_iff_global v).symm

theorem SlowMode.Global.live (h : SlowMode.Global v) (ht : 0 ≤ t) :
    t ∈ (flowPrefix v).attained :=
  h t ht

theorem Planar.live (hp : Planar v.val) (ht : 0 ≤ t) :
    t ∈ (flowPrefix v).attained :=
  live_of_limit_none hp.global ht

theorem Interference.Launch.live (b : Interference.Launch) (ht : 0 ≤ t) :
    t ∈ (flowPrefix b.state).attained :=
  live_of_pos b.global ht

theorem Phase.live (m : ℕ) (s : ℂ) (ht : 0 ≤ t) :
    t ∈ (flowPrefix (Phase.datum m s)).attained :=
  live_of_pos (Phase.global m s) ht

end APulso
