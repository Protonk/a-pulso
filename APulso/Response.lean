import APulso.Pulse
import Toromi.LifetimeComparisonEnclosure

/-! Which histories can all subsequent discounted switch-off tests distinguish?
An arbitrary single kick is already enough to separate any distinguishable pair.
The separating kick can depend on both candidates. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Real Set
noncomputable section

/-- Any nonzero initial row makes the action positive on every positive attained interval. -/
theorem flowAction_pos {u : State} (hu : u.val ≠ 0) {t : ℝ}
    (ht : 0 < t) (live : t ∈ (flowPrefix u).attained) : 0 < flowAction u t := by
  have sums := (summable_masses u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).2.1
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hu
  have pos : 0 < wiener u.val :=
    (norm_pos_iff.mpr hk).trans_le (sums.le_tsum k (fun _ _ => norm_nonneg _))
  refine intervalIntegral.integral_pos ht (density_cont u ht.le live.2)
    (fun _ _ => sq_nonneg _) ⟨0, ⟨le_rfl, ht.le⟩, ?_⟩
  rw [flowDensity, PeriodicIVP.flow.initial]
  exact sq_pos_of_pos pos

theorem observable_eq_one_iff (u : State) : observable u = 1 ↔ u.val = 0 := by
  refine ⟨fun h => ?_, observable_at_zero u⟩
  by_contra hn
  have life := global_of_pos u (by rw [h]; exact zero_lt_one)
  have live : (1:ℝ) ∈ (flowPrefix u).attained := ⟨zero_le_one, by simp [before, life]⟩
  have less : observable u < 1 := (G_le_prefix (flowPrefix u) live).trans_lt
    (exp_lt_one_iff.mpr (neg_neg_of_pos (flowAction_pos hn zero_lt_one live)))
  exact less.ne h

/-- Admissibility is preserved when negating the current velocity. -/
def cancel (u : State) : State := stateDifference (stateDifference u u) u

theorem cancel_val (u : State) : (cancel u).val = -u.val := by
  simp [cancel, stateDifference]

/-- A proposed continuation. The history supplies the starting point and the
attainment check for each coast. -/
inductive Instruction where
  | kick (d : State)
  | coast (duration : ℝ)

namespace History
variable {a b a' b' : State}

/-- One added kick followed by immediate switch-off. -/
def probe (w : History a b) (d : State) : ℝ := w.weight * observable (addKick b d)

theorem probe_le (w : History a b) (d : State) : w.probe d ≤ w.weight :=
  mul_le_of_le_one_right w.weight_pos.le (G_le_one _)

theorem probe_eq_weight_iff (w : History a b) (d : State) :
    w.probe d = w.weight ↔ d = cancel b := by
  rw [probe, mul_eq_left₀ w.weight_pos.ne', observable_eq_one_iff]
  change b.val + d.val = 0 ↔ d = cancel b
  rw [add_comm, eq_neg_iff_add_eq_zero.symm, ← cancel_val]
  exact Subtype.val_injective.eq_iff

theorem probe_cancel (w : History a b) : w.probe (cancel b) = w.weight :=
  (w.probe_eq_weight_iff _).mpr rfl

/-- The maximizing kick separates a pair whenever the larger peak is
strictly higher, or the peaks have equal heights and distinct locations. -/
theorem probe_eq_iff (w : History a b) (v : History a' b') :
    w.probe = v.probe ↔ b = b' ∧ w.action = v.action := by
  constructor
  · intro h
    have p : w.weight = v.weight := le_antisymm
      (by rw [← w.probe_cancel, h]; exact v.probe_le _)
      (by rw [← v.probe_cancel, ← h]; exact w.probe_le _)
    have d := (v.probe_eq_weight_iff (cancel b)).mp (by rw [← h, probe_cancel, p])
    have e := congrArg Subtype.val d
    rw [cancel_val, cancel_val] at e
    exact ⟨Subtype.ext (neg_injective e), neg_injective (exp_injective p)⟩
  · rintro ⟨rfl, ha⟩
    funext d
    rw [probe, probe, weight, weight, ha]

open scoped Classical in
/-- Replay a proposed suffix on the actual history. A failed coast returns
`none`, distinct from the reading `some 0` at an attained state. -/
def future {u : State} (w : History a u) : List Instruction → Option ℝ
  | [] => some (w.weight * observable u)
  | .kick d :: rest => future (w.kick d) rest
  | .coast t :: rest =>
    if ht : t ∈ (flowPrefix u).attained then future (w.coast t ht) rest else none

theorem future_eq_of_action_eq (w : History a b) (v : History a' b)
    (ha : w.action = v.action) (p : List Instruction) : w.future p = v.future p := by
  induction p generalizing b with
  | nil => rw [future, future, weight, weight, ha]
  | cons i p ih =>
    cases i with
    | kick d => exact ih (w.kick d) (v.kick d) ha
    | coast t =>
      rw [future, future]
      split
      · exact ih _ _ (by simp only [action, ha])
      · rfl

/-- The full menu includes unattainment. Equality of its answers is
equivalent to equality of velocity and accumulated action at the cut. -/
theorem future_eq_iff (w : History a b) (v : History a' b') :
    w.future = v.future ↔ b = b' ∧ w.action = v.action := by
  constructor
  · intro h
    apply (w.probe_eq_iff v).mp
    funext d
    exact Option.some.inj (congrFun h [.kick d])
  · rintro ⟨rfl, ha⟩
    exact funext (w.future_eq_of_action_eq v ha)

/-- Read the coast durations and signed increments in order, including
zero durations and zero kicks. -/
def events : {b : State} → History a b → List Instruction
  | _, .start => []
  | _, .coast w t _ => w.events ++ [.coast t]
  | _, .kick w d => w.events ++ [.kick d]

/-- Replaying every instruction from the start gives the same reply to
any later continuation, including a failure to attain a requested coast. -/
theorem future_events (w : History a b) (p : List Instruction) :
    (start (a := a)).future (w.events ++ p) = w.future p := by
  induction w generalizing p with
  | start => rfl
  | kick w d ih =>
    rw [events, List.append_assoc, ih, List.singleton_append, future]
  | coast w t ht ih =>
    rw [events, List.append_assoc, ih, List.singleton_append, future, dif_pos ht]

end History
end
end APulso
