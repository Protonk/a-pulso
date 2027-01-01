import APulso.DirectionalReply
import APulso.Directions
import APulso.Separation

/-! A fixed mark in a three-kick history. The encoder sees the direction
of the original shear. The reader can choose the new direction after the
history has been erased. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Real Filter
open scoped Topology
noncomputable section

section Table
variable {N n : ℕ} (p : Fin n → Direction N)
    (sep : ∀ i j, i ≠ j → Separate (p i) (p j)) {z ε : ℝ}

/-- One common record with a two-valued answer matrix. -/
def record (i : Fin n) := publicRecord (turn (p i))

include sep in
theorem table_entry (hz : 0 ≤ z) (i j : Fin n) :
    reply (p i) (p j) z = if i = j then z^2/2 - z/32 else z^2/2 + 3*z/32 := by
  split
  next e => rw [e, reply_same]
  next e => exact reply_other (sep i j e) hz

include sep in
/-- When the direction j is known before writing, a single bit answers
the question exactly, regardless of the number of possible histories. -/
theorem early_bit (hz : 0 ≤ z) (j : Fin n) :
    WithBits (record p) (fun i => reply (p i) (p j) z) 1 := by
  refine ⟨fun i _ => decide (i = j),
    fun _ msg => if msg 0 then z^2/2 - z/32 else z^2/2 + 3*z/32, fun i => ?_⟩
  simp only [decide_eq_true_eq, table_entry p sep hz]

include sep in
/-- The transition at z/16 includes equality. A common midpoint works
there. Below it the message must identify the entire row. -/
theorem table_iff (hz : 0 ≤ z) (he : 0 ≤ ε) (b : ℕ) :
    ApproxWithBits (record p) (fun i j => reply (p i) (p j) z) ε b ↔
      z/16 ≤ ε ∨ n ≤ 2 ^ b := by
  rcases le_or_gt (z/16) ε with big|small
  · refine iff_of_true ?_ (Or.inl big)
    refine ⟨fun _ _ => false, fun _ _ _ => z^2/2 + z/32, fun i j => ?_⟩
    simp only [table_entry p sep hz]
    split <;> rw [abs_le] <;> constructor <;> linarith
  · rw [or_iff_right small.not_ge]
    apply approxWithBits_diagonal_iff he (fun _ _ => turn_record _ _) id
    intro i j ne
    rw [id_eq, reply_same, reply_other (sep j i ne.symm) hz]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

include sep in
/-- All the edited histories for one question end at the very same
velocity. Even their undiscounted switch-off answer is known exactly. -/
theorem fresh (hz : 0 ≤ z) (i j : Fin n) :
    (∃ w : History still (single (p j) (-z/4)),
      w.events = (turn (p i)).edited (single (p j) (-z)) 1) ∧
    observable (single (p j) (-z/4)) = exp (-(z^2)/32) := by
  constructor
  · rw [turn_edited]
    by_cases e : i = j
    · subst i
      obtain ⟨w,cs,_⟩ := aligned_run (p j) z
      exact ⟨w,cs⟩
    obtain ⟨w,cs,_⟩ := separate_run (sep i j e) hz
    exact ⟨w,cs⟩
  · rw [single_G]
    congr 1
    ring

end Table

/-- Histories start and finish at rest, have zero net impulse and
spend at most 3/4 in raw price. They have only three intervention times. -/
def Returns (T : ℝ) := { w : History still still //
  w.elapsed ≤ T ∧ w.kickMass ≤ 1/4 ∧ w.impulse = 0 ∧
  ∃ (u v f : State) (t : ℝ), 0 < t ∧
    w.events = [.kick u, .coast t, .kick v, .coast t, .kick f] }

/-- Only the size ceiling is announced. -/
def Ball (z : ℝ) := {d : State // minusOne d.val ≤ z}

variable {T z ε : ℝ}

/-- Every possible choice has the prescribed strict raw budget. -/
theorem budget (hz : z ≤ 1/24) (w : Returns T) (d : Ball z) :
    3 * (w.val.kickMass + minusOne d.val.val) ≤ observable still - 1/8 := by
  rw [still_G]
  linarith only [w.property.2.1, d.property, hz]

theorem attained (hz : z ≤ 1/24) (w : Returns T) (d : Ball z) (i : ℕ) :
    (History.start (a := still)).future (w.val.edited d.val i) =
      some (w.val.insertedQ d.val i) :=
  (w.val.room_of_budget d.val (budget hz w d)).attained (by norm_num) i

/-- Put as many distinguishable directions as desired on a single shell
whose two half-lives fit in any prescribed positive horizon. -/
theorem short_directions (n : ℕ) (ht : 0 < T) :
    ∃ N : ℕ, 2 * halfLife N ≤ T ∧ ∃ p : Fin n → Direction N,
      ∀ i j, i ≠ j → Separate (p i) (p j) := by
  have grow := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have little : Tendsto (fun k => 2 * halfLife k) atTop (𝓝 0) := by
    simpa only [halfLife, Function.comp_apply, mul_zero] using
      ((tendsto_const_nhds (x := log 2)).div_atTop grow).const_mul 2
  obtain ⟨L,hL⟩ := eventually_atTop.1 (little.eventually (gt_mem_nhds ht))
  obtain ⟨N,large,p,sep⟩ := exists_directions n L
  exact ⟨N, (hL N large).le, p, sep⟩

def shortReturn {N : ℕ} (dur : 2 * halfLife N ≤ T) (p : Direction N) : Returns T := by
  refine ⟨turn p, (turn_elapsed p).trans_le dur, (turn_mass p).le, turn_impulse p,
    _, _, _, halfLife N, ?_, turn_events p⟩
  exact div_pos (log_pos (by norm_num)) (sq_pos_of_pos (Nat.cast_pos.mpr p.pos))

def chooseKick {N : ℕ} (hz : 0 ≤ z) (p : Direction N) : Ball z :=
  ⟨single p (-z), by rw [single_size, abs_neg, abs_of_nonneg hz]⟩

/-- Even with the insertion mark fixed in advance, no uniform bit bound
works over the whole ball. The reader keeps the entire public record. -/
theorem no_uniform_memory (ht : 0 < T) (hz : 0 < z) (small : z ≤ 1/24)
    (he : ε < z/16) (b : ℕ) :
    ¬ ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (d : Ball z) => w.val.contrast d.val 1) ε b := by
  intro scheme
  obtain ⟨N,dur,p,sep⟩ := short_directions (2^b + 1) ht
  have width := scheme.diagonal_le (fun i => shortReturn dur (p i))
    (fun i j => turn_record (p i) (p j)) (fun i => chooseKick hz.le (p i)) (by
      intro i j ne
      change 2*ε < |reply (p i) (p i) z - reply (p j) (p i) z|
      rw [abs_sub_comm, (opposite (sep i j ne) hz small).2.2, abs_of_pos (by positivity)]
      linarith)
  exact (Nat.lt_succ_self _).not_ge width

/-- The larger game in which both the kick and its position are chosen
late includes the game with the first cut fixed. -/
theorem no_joint_memory (ht : 0 < T) (hz : 0 < z) (small : z ≤ 1/24)
    (he : ε < z/16) (b : ℕ) :
    ¬ ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (q : Ball z × ℕ) => w.val.contrast q.1.val q.2) ε b := by
  intro scheme
  exact no_uniform_memory ht hz small he b (scheme.restrict id (fun d => (d,1)))

/-- For the very same game with the mark fixed, a writer who knows d
only needs to store one bounded scalar. The width is uniform in d. -/
theorem announced (T : ℝ) (small : z ≤ 1/24) (he : 0 < ε) (d : Ball z) :
    ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (_ : Unit) => w.val.contrast d.val 1) ε (binBits 1 (-log (1/8)) ε) := by
  have encode := approxWithBits_of_bins (record := fun w : Returns T => publicRecord w.val)
    (answer := fun w (_ : Unit) => w.val.contrast d.val 1)
    (fun _ _ => ()) he
    (fun w _ => (w.val.room_of_budget d.val (budget small w d)).contrast_le (by norm_num) 1)
    (fun _ _ _ _ => by simpa using he.le)
  simpa only [Fintype.card_unit] using encode

/-- The reader asks only whether the final discounted reading would rise. -/
def helps (w : Returns T) (d : Ball z) : Bool := decide (w.val.reading < w.val.insertedQ d.val 1)

theorem helps_iff (small : z ≤ 1/24) (w : Returns T) (d : Ball z) :
    helps w d = true ↔ w.val.contrast d.val 1 < 0 := by
  have r := w.val.room_of_budget d.val (budget small w d)
  have h : (0 : ℝ) < 1/8 := by norm_num
  rw [helps, decide_eq_true_eq, History.contrast, sub_neg, neg_lt_neg_iff,
    log_lt_log_iff (h.trans_le r.original_floor) (h.trans_le (r.inserted_floor 1))]

/-- Asking for a single bit of output still requires unbounded memory. -/
theorem no_decision_memory (ht : 0 < T) (hz : 0 < z) (small : z ≤ 1/24) (b : ℕ) :
    ¬ WithBits (fun w : Returns T => publicRecord w.val) (fun w (d : Ball z) => helps w d) b := by
  rintro ⟨send, read, good⟩
  obtain ⟨N,dur,p,sep⟩ := short_directions (2^b+1) ht
  let w (i) := shortReturn dur (p i)
  have inj : Function.Injective (fun i => send (w i)) := by
    intro i j same
    by_contra ne
    have eq : publicRecord (w i).val = publicRecord (w j).val := turn_record (p i) (p j)
    have answers : helps (z := z) (w i) = helps (w j) :=
      (good (w i)).symm.trans ((congr (congrArg read eq) same).trans (good (w j)))
    have iff := helps_iff small (w i) (chooseKick hz.le (p i))
    rw [answers, helps_iff small] at iff
    obtain ⟨yes,no,_⟩ := opposite (sep i j ne) hz small
    exact no.not_ge (iff.mpr yes).le
  have width : 2^b+1 ≤ 2^b := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj
  exact (Nat.lt_succ_self _).not_ge width

end
end APulso.Modes

namespace APulso.Example
open Toromi.Lifetime Toromi.Lifetime.Certificate Real APulso.Modes

/-- On the first coordinate axis, the same three kicks at every frequency
return the shear to rest with fixed action and zero net impulse. -/
theorem loop {N : ℕ} (h : 0 < N) :
    ∃ w : History (shearState 0) (shearState 0),
      w.elapsed = 2 * (log 2 / (N:ℝ)^2) ∧ w.impulse = 0 ∧
      3 * w.kickMass = 3 / 4 ∧ w.action = 1 / 192 := by
  let p : Direction N := ⟨(N,0,0), rfl, by
    simp [Toromi.Sobolev.length, Toromi.Sobolev.vector, EuclideanSpace.norm_eq,
      Fin.sum_univ_three], h⟩
  exact ⟨turn p, turn_elapsed p, turn_impulse p,
    (congrArg (fun x => 3 * x) (turn_mass p)).trans (by norm_num), turn_action p⟩

/-- The discounted observable stays strictly below one as the loop shrinks,
even though the velocity returns to rest and the budget has a strict margin. -/
theorem short_loop {ε : ℝ} (he : 0 < ε) :
    ∃ w : History (shearState 0) (shearState 0),
      0 < w.elapsed ∧ w.elapsed < ε ∧ w.impulse = 0 ∧ w.cost ≤ 3 / 4 ∧
      w.weight * observable (shearState 0) = exp (-(1:ℝ) / 192) := by
  obtain ⟨N,d,p,_⟩ := short_directions 1 (half_pos he)
  have hn := (p 0).pos
  obtain ⟨w,time,net,mass,act⟩ := loop hn
  refine ⟨w, ?_, time.trans_lt (d.trans_lt (half_lt_self he)), net,
    w.cost_le_kickMass.trans_eq mass, ?_⟩
  · rw [time]
    have : 0 < log 2 := log_pos (by norm_num)
    positivity
  · rw [History.weight, act, shear_zero, mul_one, neg_div]

end APulso.Example
