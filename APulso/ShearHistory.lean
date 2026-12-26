import APulso.Replay
import APulso.Response
import APulso.Shear

/-! Realize each prescribed heat factor and kick in chronological order.
The scalar record comes from the very history we construct. -/

namespace APulso.Shear
open APulso.Replay Toromi Toromi.Lifetime Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Real
noncomputable section

def duration (N : ℕ) (c : Move) : ℝ := -log c.q / (N : ℝ)^2

variable {N : ℕ} (h : 0 < N) {a : State}

def eventsOf (c : Move) : List Instruction :=
  [.coast (duration N c), .kick (wave h c.d)]

theorem duration_nonneg (c : Move) (v : 0 < c.q ∧ c.q ≤ 1) :
    0 ≤ duration N c :=
  div_nonneg (neg_nonneg.mpr (log_nonpos v.1.le v.2)) (sq_nonneg _)

include h in
theorem duration_factor (c : Move) (v : 0 < c.q) :
    exp (-(N : ℝ)^2 * duration N c) = c.q := by
  have nz : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [show -(N : ℝ)^2 * duration N c = log c.q by unfold duration; field_simp,
      exp_log v]

/-- An attained history together with its physical and scalar totals. -/
structure Realization (a b : State) (events : List Instruction)
    (t : ℝ) (d : Coeffs) (m A C : ℝ) where
  history : History a b
  order : history.events = events
  elapsed : history.elapsed = t
  impulse : history.impulse = d
  kickMass : history.kickMass = m
  action : history.action = A
  cost : history.cost = C

/-- Extend an actual prefix by the coast and kick specified by one move.
The cost of the kick uses the action including this coast. -/
def advance (s : Frame) (w : History a (wave h s.x))
    (hw : w.action = s.action) (hc : w.cost = s.cost)
    (c : Move) (v : 0 < c.q ∧ c.q ≤ 1) :
    Realization a (wave h (step s c).x) (w.events ++ eventsOf h c) (w.elapsed + duration N c)
      (w.impulse + (wave h c.d).val) (w.kickMass + |c.d|)
      (step s c).action (step s c).cost := by
  have ht := duration_nonneg (N := N) c v
  have live := wave_live h s.x ht
  have endpt : addKick (PeriodicIVP.flow.value (wave h s.x) (duration N c))
      (wave h c.d) = wave h (step s c).x := by
    rw [wave_flow h s.x ht, duration_factor h c v.1, add_wave]
    rfl
  have act : (w.coast _ live).action = (step s c).action := by
    rw [History.action, hw, wave_action h _ ht, duration_factor h c v.1]
    rfl
  rw [← endpt]
  refine ⟨(w.coast _ live).kick (wave h c.d), ?_, rfl, rfl, ?_, act, ?_⟩
  · simp [History.events, eventsOf]
  · simp only [History.kickMass, wave_size]
  · unfold History.cost
    rw [History.kickSum, mul_add, History.kickSum, History.weight, act, wave_size]
    change w.cost + 3 * (exp (-(step s c).action) * |c.d|) = _
    rw [hc, ← mul_assoc]
    rfl

/-- A valid list can follow any prefix with the given shear and totals. -/
def realize (s : Frame) (w : History a (wave h s.x))
    (hw : w.action = s.action) (hc : w.cost = s.cost)
    (cs : List Move) (v : Valid cs) :
    Realization a (wave h (run s cs).x) (w.events ++ cs.flatMap (eventsOf h))
      (w.elapsed + (cs.map (duration N)).sum)
      (w.impulse + (wave h (cs.map Move.d).sum).val)
      (w.kickMass + (cs.map (fun c => |c.d|)).sum)
      (run s cs).action (run s cs).cost := by
  induction cs generalizing s with
  | nil =>
    simp only [run_nil, List.flatMap_nil, List.append_nil, List.map_nil, List.sum_nil,
      linear h 0, zero_smul, add_zero]
    exact ⟨w, rfl, rfl, rfl, rfl, hw, hc⟩
  | cons c cs ih =>
    let z := advance h s w hw hc c (v c List.mem_cons_self)
    let r := ih (step s c) z.history z.action z.cost
      (fun d hd => v d (List.mem_cons_of_mem c hd))
    rw [run_cons]
    refine ⟨r.history, ?_, ?_, ?_, ?_, r.action, r.cost⟩
    · rw [r.order, z.order, List.append_assoc, List.flatMap_cons]
    · rw [r.elapsed, z.elapsed, add_assoc, List.map_cons, List.sum_cons]
    · rw [r.impulse, z.impulse, add_assoc, List.map_cons, List.sum_cons,
          linear h c.d, linear h (cs.map Move.d).sum,
          linear h (c.d + (cs.map Move.d).sum), add_smul]
    · rw [r.kickMass, z.kickMass, add_assoc, List.map_cons, List.sum_cons]

variable (cs : List Move) (v : Valid cs)

private def fromRest := realize h rest History.start rfl (mul_zero 3) cs v

/-- The actual history from rest along the prescribed schedule. -/
def execute : History (wave h 0) (wave h (run rest cs).x) :=
  (fromRest h cs v).history

theorem execute_events : (execute h cs v).events = cs.flatMap (eventsOf h) :=
  (fromRest h cs v).order.trans (List.nil_append _)

theorem execute_elapsed : (execute h cs v).elapsed = (cs.map (duration N)).sum :=
  (fromRest h cs v).elapsed.trans (zero_add _)

theorem execute_impulse : (execute h cs v).impulse = (wave h (cs.map Move.d).sum).val :=
  (fromRest h cs v).impulse.trans (zero_add _)

theorem execute_kickMass : (execute h cs v).kickMass = (cs.map (fun c => |c.d|)).sum :=
  (fromRest h cs v).kickMass.trans (zero_add _)

theorem execute_action : (execute h cs v).action = (run rest cs).action :=
  (fromRest h cs v).action

theorem execute_cost : (execute h cs v).cost = (run rest cs).cost :=
  (fromRest h cs v).cost

theorem execute_reading :
    (execute h cs v).weight * observable (wave h (run rest cs).x) =
      exp (-loss (run rest cs)) := by
  rw [History.weight, execute_action, wave_observable, ← exp_add, loss, neg_add, neg_div]

private theorem trace_entry (s : Frame) (pre : List Move) (c : Move) (later : List Move) :
    let t := run s (pre ++ [c])
    (trace s (pre ++ c :: later))[pre.length]? = some (c.q, |c.d|, |t.x|, t.action, t.cost) := by
  induction pre generalizing s with
  | nil => rfl
  | cons d pre ih => simpa only [List.cons_append, List.length_cons, trace,
      List.getElem?_cons_succ, run_cons] using ih (step s d)

/-- The recorded entry at each cut is a measurement of the actual prefix. -/
theorem execute_trace (pre : List Move) (c : Move) (later : List Move)
    (valid : Valid (pre ++ [c])) :
    (trace rest (pre ++ c :: later))[pre.length]? =
      some (exp (-(N : ℝ)^2 * duration N c), minusOne (wave h c.d).val,
        minusOne (wave h (run rest (pre ++ [c])).x).val,
        (execute h (pre ++ [c]) valid).action, (execute h (pre ++ [c]) valid).cost) := by
  have hq := (valid c (by simp)).1
  rw [duration_factor h c hq, wave_size, wave_size, execute_action, execute_cost]
  exact trace_entry rest pre c later

end
end APulso.Shear
