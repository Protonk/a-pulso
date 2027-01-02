import APulso.Restart

/-! An observation chosen before the second date. The comparison
is always with the original reading. It need not order two later
readings. Use the numerical extension at an unattained wait. -/

namespace APulso.Prepared
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Real
noncomputable section

/-- The question gives a strictly smaller discounted answer at
every positive delay, including a failed request. -/
def Falls (a : State) (cs : List Instruction) : Prop :=
  ∀ h : ℝ, 0 < h → payoff (.coast h :: cs) a < payoff cs a

theorem of_attained {a : State} {cs : List Instruction} (pos : 0 < payoff cs a)
    (drop : ∀ h : ℝ, 0 < h → h ∈ (flowPrefix a).attained →
      payoff (.coast h :: cs) a < payoff cs a) : Falls a cs := by
  intro h ht
  by_cases live : h ∈ (flowPrefix a).attained
  · exact drop h ht live
  rwa [payoff_coast_of_dead _ _ live]

/-- Prepare a question at an attained future state. Put that wait
inside the question and it works at the original state. No hypothesis
of attainment is needed for the sum of the two durations. -/
theorem prepend {a : State} {cs : List Instruction} {s : ℝ}
    (live : s ∈ (flowPrefix a).attained)
    (drop : Falls (PeriodicIVP.flow.value a s) cs) : Falls a (.coast s :: cs) := by
  intro h hh
  rw [← payoff_split_coast cs a hh.le live.1, add_comm h s,
    payoff_split_coast cs a live.1 hh.le, payoff_coast_of_live _ _ live,
    payoff_coast_of_live cs _ live]
  exact mul_lt_mul_of_pos_left (drop h hh) (exp_pos _)

/-- Both cuts are attained and priced from the same origin.
The observer need not have been told the prior discount. -/
theorem compare {a : State} {cs : List Instruction} {p h : ℝ}
    (drop : Falls a cs) (hp : 0 < p) (hh : 0 < h) (live : h ∈ (flowPrefix a).attained) :
    p * exp (-flowAction a h) * payoff cs (PeriodicIVP.flow.value a h) < p * payoff cs a := by
  rw [mul_assoc, ← payoff_coast_of_live cs _ live]
  exact mul_lt_mul_of_pos_left (drop h hh) hp

end
end APulso.Prepared
