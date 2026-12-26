import APulso.Fresh

/-! Recover a bound for the undiscounted terminal readings from uniform
error bounds on discounted tests. Only the first program needs a fixed
positive lower bound on its payoff. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure

theorem fresh_mem (cs : List Instruction) (a : State) : fresh cs a ∈ Set.Icc (0:ℝ) 1 := by
  induction cs generalizing a with
  | nil => rw [fresh_nil]; exact ⟨G_nonneg _, G_le_one _⟩
  | cons c cs ih =>
    cases c with
    | kick d => rw [fresh_kick]; exact ih _
    | coast t =>
      by_cases live : t ∈ (flowPrefix a).attained
      · rw [fresh_coast_of_live _ _ live]; exact ih _
      · rw [fresh_coast_of_dead _ _ live]; exact ⟨le_rfl, zero_le_one⟩

theorem abs_fresh_le_one (cs : List Instruction) (a : State) : |fresh cs a| ≤ 1 := by
  rw [abs_of_nonneg (fresh_mem cs a).1]
  exact (fresh_mem cs a).2

private theorem extend_history {a b : State} (w : History a b) (cs : List Instruction)
    (pos : 0 < payoff cs b) :
    ∃ u, ∃ v : History a u, v.events = w.events ++ cs := by
  induction cs generalizing b with
  | nil => exact ⟨b, w, (List.append_nil _).symm⟩
  | cons c cs ih =>
    cases c with
    | kick d =>
      rw [payoff_kick] at pos
      simpa only [History.events, List.append_assoc, List.singleton_append] using
        ih (w.kick d) pos
    | coast t =>
      have live : t ∈ (flowPrefix b).attained := by
        by_contra dead
        rw [payoff_coast_of_dead _ _ dead] at pos
        exact pos.false
      rw [payoff_coast_of_live _ _ live] at pos
      simpa only [History.events, List.append_assoc, List.singleton_append] using
        ih (w.coast t live) (pos_of_mul_pos_right pos (Real.exp_pos _).le)

/-- Positive payoff supplies a realized history, whose endpoint and
weight can then be used for all continuation tests at once. -/
theorem history_of_payoff_pos {a : State} {cs : List Instruction} (pos : 0 < payoff cs a) :
    ∃ u, ∃ w : History a u, w.events = cs :=
  extend_history .start cs pos

variable {a b : State} {cs ds : List Instruction} {m k E : ℝ}

/-- Compare with a given endpoint, allowing its observable to be zero. -/
theorem fresh_state_gap (hm : 0 < m) (hc : m ≤ payoff cs a) (hk : 0 ≤ k)
    (tests : ∀ tail, |payoff (cs ++ tail) a - k * payoff tail b| ≤ E) :
    m * |fresh cs a - observable b| ≤ 2 * E := by
  obtain ⟨u, w, rfl⟩ := history_of_payoff_pos (hm.trans_le hc)
  rw [w.original] at hc
  have low : m ≤ w.weight := hc.trans (mul_le_of_le_one_right w.weight_pos.le (G_le_one _))
  have probes (d : State) :
      |w.weight * observable (addKick u d) - k * observable (addKick b d)| ≤ E := by
    simpa only [w.payoff_events, payoff_kick, payoff] using tests [.kick d]
  rw [w.fresh_original]
  apply (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans
  have zero (v : State) : addKick v (stateDifference a a) = v :=
    Subtype.ext (by simp [addKick, stateDifference])
  simpa only [zero] using probe_fresh_gap w.weight_pos.le hk probes (stateDifference a a)

/-- The second program may have a different weight and an extra
nonnegative factor. Both are absorbed into the endpoint comparison. -/
theorem fresh_gap (hm : 0 < m) (hc : m ≤ payoff cs a) (hd : 0 < payoff ds b) (hk : 0 ≤ k)
    (tests : ∀ tail, |payoff (cs ++ tail) a - k * payoff (ds ++ tail) b| ≤ E) :
    m * |fresh cs a - fresh ds b| ≤ 2 * E := by
  obtain ⟨u, w, rfl⟩ := history_of_payoff_pos hd
  rw [w.fresh_original]
  apply fresh_state_gap hm hc (mul_nonneg hk w.weight_pos.le)
  intro tail
  rw [mul_assoc, ← w.payoff_events]
  exact tests tail

end APulso
