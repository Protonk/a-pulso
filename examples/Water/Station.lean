import Water
import Water.Reading
import APulso.Payoff

/- A recorder at one cell. The inputs are signed velocity
increments (mean, contrast) and nonnegative local times. The statements
are over the reals. No hypothesis about the pool's trajectories is made. -/
namespace Water.Station
open APulso Real Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.TorusSeries
open scoped NNReal
noncomputable section

abbrev Reading := ℝ × ℝ
abbrev Event := Reading × ℝ≥0

def fastMoment (p : Reading) := p.2 - tilt (√2) * p.1

theorem hand (p : Reading) (i : ℝ) :
    fastMoment (p + (i, tilt (√2)*i)) = fastMoment p := by
  simp [fastMoment]
  ring

theorem damp (t : ℝ) (p : Reading) :
    fastMoment (step t p) = exp (-9*t) * fastMoment p := by
  have e : (√2)^2 = 2 := sq_sqrt (by norm_num)
  simp only [fastMoment, step, meanStep, shearStep, middle, crossWeight, tilt, slow, fast]
  ring_nf
  rw [e]
  ring

theorem join (t u : ℝ≥0) (p : Reading) :
    step u (step t p) = step ((t:ℝ) + u) p := by
  obtain ⟨a,b,h⟩ := spans p.1 p.2
  rw [Prod.mk.eta] at h
  have bound : (0:ℝ) ≤ (t:ℝ) + (u:ℝ) := add_nonneg t.2 u.2
  rw [← h, (column a b t t.2).2.2, (column _ _ u u.2).2.2,
      (column a b ((t:ℝ) + (u:ℝ)) bound).2.2]
  simp only [slow, fast, neg_add, mul_add, exp_add, mul_assoc]

theorem difference (t : ℝ) (p q d : Reading) :
    step t (p+d) - step t (q+d) = step t (p-q) := by
  apply Prod.ext <;> simp [step, meanStep, shearStep] <;> ring

def play : List Event → Reading → Reading
  | [], p => p
  | (d,t)::tail, p => play tail (step t (p+d))

def clock : List Event → ℝ≥0
  | [] => 0
  | (_,t)::tail => t + clock tail

/-- Playing the same list of increments and clocks on any pair of
columns leaves precisely the free evolution of their initial difference. -/
theorem common (events : List Event) (p q : Reading) :
    play events p - play events q = step (clock events) (p-q) := by
  induction events generalizing p q with
  | nil =>
    apply Prod.ext <;> simp [step, play, clock, slow, fast, middle, crossWeight, meanStep, shearStep]
  | cons e es ih =>
    obtain ⟨d,t⟩ := e
    rw [play, play, ih, difference, join, clock, NNReal.coe_add]

/-- An arbitrary recording contributes one term independent of the start.
Two recordings can have different lengths and different subdivisions. -/
theorem response (es : List Event) (p : Reading) :
    play es p = step (clock es) p + play es 0 := by
  have h := common es p 0
  rw [sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

/-- Compare the edited column under its own recording with the same column
under the original one. Fixed-start replay isolates the extra contribution
of the changed clock from the two responses measured from rest. -/
theorem reply (live original : List Event) (edited : Reading) :
    play live edited - play original edited =
      (step (clock live) edited - step (clock original) edited) +
      (play live 0 - play original 0) := by
  rw [response live edited, response original edited]
  abel

def means (es : List Event) : List Event :=
  es.map fun e => ((e.1.1, 0), e.2)

def contrasts (es : List Event) : List Event :=
  es.map fun e => ((0, e.1.2), e.2)

/-- Attribute the response from rest to two disjoint parts of the input.
Each part keeps every clock, including the ones after zero increments. -/
theorem split (es : List Event) (p q : Reading) :
    play es (p+q) = play (means es) p + play (contrasts es) q := by
  induction es generalizing p q with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨⟨m,s⟩,t⟩ := e
    have linear : step t (p+q+(m,s)) =
        step t (p+(m,0)) + step t (q+(0,s)) := by
      apply Prod.ext <;> simp [step, meanStep, shearStep] <;> ring
    simp only [means, contrasts, List.map_cons, play, linear]
    exact ih _ _

theorem from_rest (es : List Event) :
    play es 0 = play (means es) 0 + play (contrasts es) 0 := by
  simpa using split es 0 0

theorem mean_gap (es : List Event) (m s r : ℝ) :
    (play es (m,s)).1 - (play es (m,r)).1 =
      crossWeight (√2) (slow exp (clock es)) (fast exp (clock es)) * (s-r) := by
  have h := congrArg Prod.fst (common es (m,s) (m,r))
  simpa [step, meanStep] using h

/-- Realize both signed moments by a single periodic shear. -/
def state (p : Reading) :=
  Column.profile (amplitudes p.1 p.2).1 (amplitudes p.1 p.2).2

/-- The station records velocities, with depth already divided out. -/
theorem measure_state (p : Reading) : Column.measure (state p) = p :=
  read_amplitudes p.1 p.2

/-- At the red bead, the layer velocities are `m+s` and `m-s` in m/s.
The weighted contact reading determines the slow amplitude returned by
`toys.coast(red, 0).a`. -/
theorem saved (p : Reading) (h rate : ℝ) :
    let contact := contactBlend (tilt (√2)) p.1 p.2
    let q := step (Water.clock rate 0 h) p
    contact = (√2/2) * (p.1 + p.2) + (1 - √2/2) * (p.1 - p.2) ∧
      (amplitudes q.1 q.2).1 = π * (2 + √2) / 8 * contact := by
  have zero : step (Water.clock rate 0 h) p = p := by
    simp [Water.clock, step, slow, fast, middle, crossWeight, meanStep, shearStep]
  intro contact q
  refine ⟨contact_layers p.1 p.2, ?_⟩
  unfold q
  rw [zero]
  exact slow_from_contact p.1 p.2

/-- A zero clock keeps adjacent kicks separate in a single program. -/
def program : List Event → List Instruction
  | [] => []
  | (d,t)::es => .kick (state d) :: .coast t :: program es

theorem state_add (p d : Reading) : addKick (state p) (state d) = state (p+d) := by
  have combine (k : Wave.Mode) (a b : ℝ) :
      (Wave.cosine k a).val + (Wave.cosine k b).val = (Wave.cosine k (a+b)).val := by
    rw [Wave.cosine_scaled k a, Wave.cosine_scaled k b, Wave.cosine_scaled k (a+b), add_smul]
  apply Subtype.ext
  simp only [state, Column.profile, addKick]
  rw [add_add_add_comm, combine, combine]
  simp only [amplitudes, reconstruct, Prod.fst_add, Prod.snd_add]
  ring_nf

theorem decode (a b : ℝ) :
    amplitudes (Column.moments a b).1 (Column.moments a b).2 = (a,b) := by
  have e : (√2)^2 = 2 := sq_sqrt (by norm_num)
  rw [Column.moments_eq]
  apply Prod.ext <;> simp only [amplitudes, reconstruct, tilt] <;>
    field_simp <;> ring_nf <;> rw [e] <;> ring

theorem evolve (p : Reading) (t : ℝ≥0) :
    (t:ℝ) ∈ (flowPrefix (state p)).attained ∧
    PeriodicIVP.flow.value (state p) t = state (step t p) := by
  obtain ⟨a,b,h⟩ := spans p.1 p.2
  rw [Prod.mk.eta] at h
  obtain ⟨live,value,update⟩ := column a b t t.2
  rw [← h, update]
  simp only [state, decode]
  exact ⟨live, value⟩

/-- The signed surface velocity of the isolated column at local time `t`. -/
theorem surface (p : Reading) (t : ℝ≥0) :
    (velocity (PeriodicIVP.flow.value (state p) t).val 2 ![0,0,0]).re =
      surfaceVelocity π (√2) (step t p).1 (step t p).2 := by
  rw [(evolve p t).2]
  generalize step (t:ℝ) p = q
  have h := surface_eq (amplitudes q.1 q.2).1 (amplitudes q.1 q.2).2
  rw [read_amplitudes] at h
  exact h.symm

/-- For `toys.coast(sample, dt)`, use `p = (sample.m, sample.s)` in m/s,
fixed depth `h` in metres, mixing rate in m²/s and `dt` in seconds.
`Water.clock` gives the dimensionless time of this single coast. -/
theorem coast (p : Reading) (h rate dt : ℝ) (hh : 0 < h) (hr : 0 ≤ rate) (hd : 0 ≤ dt) :
    let t := Water.clock rate dt h
    let q := step t p
    let v := PeriodicIVP.flow.value (state p) t
    t ∈ (flowPrefix (state p)).attained ∧ v = state q ∧ Column.measure v = q ∧
      (velocity v.val 2 ![0,0,0]).re = surfaceVelocity π (√2) q.1 q.2 := by
  intro t q v
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hr hd) (mul_pos hh hh).le
  obtain ⟨live, value⟩ := evolve p ⟨t, ht⟩
  exact ⟨live, value, (congrArg Column.measure value).trans (measure_state q), surface p ⟨t, ht⟩⟩

/-- Realize every prefix, so evaluating a tape never uses the convention
for a missing endpoint. -/
def extend {u : State} : (es : List Event) → (p : Reading) → History u (state p) →
    History u (state (play es p))
  | [], _, h => h
  | (d,t)::es, p, h => by
    have k := h.kick (state d)
    rw [state_add] at k
    have c := k.coast t (evolve (p+d) t).1
    rw [(evolve (p+d) t).2] at c
    exact extend es _ c

def remaining (p : Reading) :=
  Column.tail (amplitudes p.1 p.2).1 (amplitudes p.1 p.2).2

def action : List Event → Reading → ℝ
  | [], _ => 0
  | (d,t)::es, p =>
    remaining (p+d) - remaining (step t (p+d)) + action es (step t (p+d))

theorem spent (p : Reading) (t : ℝ≥0) :
    flowAction (state p) t = remaining p - remaining (step t p) := by
  obtain ⟨a,b,h⟩ := spans p.1 p.2
  rw [Prod.mk.eta] at h
  rw [← h, (column a b t t.2).2.2]
  simp only [state, remaining, decode]
  exact Column.profile_action a b t t.2

/-- The terminal reading starts afresh. The program pays also for the
coasts already taken. -/
theorem discounted (es : List Event) (p : Reading) :
    payoff (program es) (state p) =
      exp (-action es p) * exp (-remaining (play es p)) := by
  induction es generalizing p with
  | nil =>
    simp only [program, payoff, action, play, neg_zero, exp_zero, one_mul]
    exact Column.profile_reading _ _
  | cons e es ih =>
    obtain ⟨d,t⟩ := e
    rw [program, payoff_kick, state_add, payoff_coast_of_live _ _ (evolve (p+d) t).1,
      (evolve (p+d) t).2, spent, ih, action, play, neg_add, exp_add, mul_assoc]

/-- Charge the kick before paying for the coast. Later kicks carry the
weight left by that coast. -/
def cost : List Event → Reading → ℝ
  | [], _ => 0
  | (d,t)::es, p => 3 * minusOne (state d).val +
    exp (-(remaining (p+d) - remaining (step t (p+d)))) * cost es (step t (p+d))

theorem charge (es : List Event) (p : Reading) :
    |payoff (program es) (state p) - observable (state p)| ≤ cost es p := by
  induction es generalizing p with
  | nil => simp [program, payoff, cost]
  | cons e es ih =>
    obtain ⟨d,t⟩ := e
    have kick := kick_bound (state p) (state d)
    rw [state_add] at kick
    obtain ⟨live,update⟩ := evolve (p+d) t
    rw [program, payoff_kick, state_add, payoff_coast_of_live _ _ live, cost, add_comm (3 * _)]
    refine (abs_sub_le _ (observable (state (p+d))) _).trans (add_le_add ?_ kick)
    rw [observable_restart _ live, update, ← mul_sub, abs_mul, abs_of_pos (exp_pos _), spent]
    exact mul_le_mul_of_nonneg_left (ih _) (exp_pos _).le

def contrastPrice {R : Type} [Mul R] [Div R] [OfNat R 3] [OfNat R 4]
    (absolute : R → R) (pi rootTwo error : R) :=
  3 * pi * (rootTwo / 4) * absolute error

theorem contrast_bound (cs : List Instruction) (m s r : ℝ) :
    |payoff cs (state (m,s)) - payoff cs (state (m,r))| ≤
      contrastPrice abs π (√2) (s-r) := by
  unfold contrastPrice
  have eq : (state (m,s)).val - (state (m,r)).val = (state (0,s-r)).val := by
    have h := congrArg Subtype.val (state_add (m,r) (0,s-r))
    simp only [addKick, Prod.mk_add_mk, add_zero, add_sub_cancel] at h
    change _ = (state (0,s-r)).val
    rw [← h, add_sub_cancel_left]
  apply (payoff_lipschitz cs _ _).trans
  rw [eq, state, Column.profile_size]
  simp only [amplitudes, reconstruct, mul_zero, sub_zero, zero_add, abs_mul,
    abs_of_pos (by positivity : 0 < π/2), abs_of_pos (by positivity : 0 < 3*π/2),
    abs_of_pos (by positivity : 0 < √2/4)]
  exact le_of_eq (by ring)

/-- Retain the measured mean and substitute any estimate for the fast
moment. One bound prices the substitution for every common program. -/
theorem reconstruction_bound (cs : List Instruction) (p : Reading) (estimate : ℝ) :
    |payoff cs (state p) - payoff cs (state (p.1, estimate + tilt (√2) * p.1))| ≤
      contrastPrice abs π (√2) (fastMoment p - estimate) := by
  have e : fastMoment p - estimate = p.2 - (estimate + tilt (√2) * p.1) := by
    unfold fastMoment
    ring
  rw [e]
  exact contrast_bound cs p.1 p.2 _

end
end Water.Station
