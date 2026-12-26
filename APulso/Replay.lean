import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A chronological schedule on one shear. A move waits for the prescribed
heat factor, then adds a signed increment. The scalar calculation is exact.
`APulso.ShearHistory` realizes valid lists as attained Toromi histories. -/

namespace APulso.Replay
noncomputable section

structure Move where
  q : ℝ
  d : ℝ

/-- Heat can preserve or decrease the amplitude magnitude. The factor
cannot vanish in finite time. -/
def Valid (cs : List Move) : Prop :=
  ∀ c ∈ cs, 0 < c.q ∧ c.q ≤ 1

structure Frame where
  x : ℝ
  action : ℝ
  cost : ℝ

def rest : Frame := ⟨0, 0, 0⟩

def step (s : Frame) (c : Move) : Frame :=
  let y := c.q * s.x
  let A := s.action + (s.x ^ 2 - y ^ 2) / 2
  ⟨y + c.d, A, s.cost + 3 * Real.exp (-A) * |c.d|⟩

def run (s : Frame) (cs : List Move) : Frame := cs.foldl step s

/-- Negative logarithm of the discounted switch-off reading, including
the remaining unforced action of this shear. -/
def loss (s : Frame) : ℝ := s.action + s.x ^ 2 / 2

/-- At each intervention retain the gap factor, the magnitude of the
kick and of the outgoing amplitude, accumulated action and price. -/
def trace (s : Frame) : List Move → List (ℝ × ℝ × ℝ × ℝ × ℝ)
  | [] => []
  | c :: cs =>
    let t := step s c
    (c.q, |c.d|, |t.x|, t.action, t.cost) :: trace t cs

/-- The later kicks weighted back to the cut. -/
def future : List Move → ℝ
  | [] => 0
  | c :: cs => c.q * (c.d + future cs)

def sensitivity (s : Frame) (cs : List Move) : ℝ := s.x + future cs

def insert (s : Frame) (z : ℝ) : Frame := step s ⟨1, z⟩

@[simp] theorem run_nil (s : Frame) : run s [] = s := rfl

@[simp] theorem run_cons (s : Frame) (c : Move) (cs : List Move) :
    run s (c :: cs) = run (step s c) cs := rfl

theorem run_append (s : Frame) (cs ds : List Move) :
    run s (cs ++ ds) = run (run s cs) ds := List.foldl_append

@[simp] theorem valid_append (cs ds : List Move) :
    Valid (cs ++ ds) ↔ Valid cs ∧ Valid ds := by
  simp [Valid, or_imp, forall_and]
  exact and_and_and_comm

@[simp] theorem valid_cons (c : Move) (cs : List Move) :
    Valid (c :: cs) ↔ (0 < c.q ∧ c.q ≤ 1) ∧ Valid cs := by
  simp [Valid]

/-- If we stop here, the coast drops out of the loss. The kick sees
the amplitude just before it is applied. -/
theorem loss_step (s : Frame) (c : Move) :
    loss (step s c) - loss s = c.d * (c.q * s.x) + c.d ^ 2 / 2 := by
  dsimp [loss, step]
  ring

/-- Splitting a schedule leaves a cross term between the amplitude at
the cut and the later interventions. -/
theorem cut (s : Frame) (cs : List Move) :
    loss (run s cs) = loss s + s.x * future cs + loss (run rest cs) := by
  induction cs generalizing s with
  | nil => simp [loss, rest, future]
  | cons c cs ih =>
    rw [run_cons, run_cons, ih (step s c), ih (step rest c)]
    dsimp [loss, step, rest, future]
    ring

/-- The same extra kick compared to the unmodified run, with the
remaining gaps and signed kicks held fixed in both trials. -/
theorem replay (s : Frame) (cs : List Move) (z : ℝ) :
    loss (run (insert s z) cs) - loss (run s cs) = z * sensitivity s cs + z ^ 2 / 2 := by
  rw [cut, cut s cs]
  dsimp [sensitivity, insert, step, loss]
  ring

/-- Removing one kick preserves its preceding gap. The difference
between the final and immediate effects is exactly its interaction with
all later kicks. Both effects here are actual minus omitted. -/
theorem omission (s : Frame) (c : Move) (cs : List Move) :
    loss (run s (c :: cs)) - loss (run s ({c with d := 0} :: cs)) =
      (loss (step s c) - loss s) + c.d * future cs := by
  rw [run_cons, run_cons, cut (step s c), cut (step s {c with d := 0})]
  dsimp [loss, step]
  ring

/-- Completing the square gives the maximum saving and the unique
extra kick that achieves it, with the entire suffix replayed. -/
theorem best_insert (s : Frame) (cs : List Move) (z : ℝ) :
    loss (run s cs) - loss (run (insert s z) cs) ≤ sensitivity s cs ^ 2 / 2 ∧
    (loss (run s cs) - loss (run (insert s z) cs) = sensitivity s cs ^ 2 / 2 ↔
      z = -sensitivity s cs) := by
  have e : sensitivity s cs ^ 2 / 2 -
      (loss (run s cs) - loss (run (insert s z) cs)) = (z + sensitivity s cs) ^ 2 / 2 := by
    rw [← neg_sub (loss (run (insert s z) cs)), replay]
    ring
  constructor
  · exact sub_nonneg.mp (e.ge.trans' (by positivity))
  · rw [eq_comm, ← sub_eq_zero, e]
    simp [eq_neg_iff_add_eq_zero]

end
end APulso.Replay
