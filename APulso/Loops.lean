import APulso.Signs

/-! Independently oriented return loops. Each bit changes three signed
kicks and leaves the full scalar trace unchanged. Shrinking the amplitude
keeps the same strict budget for any number of loops. -/

namespace APulso.Loops
open APulso.Replay
noncomputable section

/-- Every gap is a heat half-life, including the first gap from rest. -/
def block (r : ℝ) (b : Bool) : List Move :=
  let x := if b then r else -r
  [⟨1/2, x⟩, ⟨1/2, -(3*x/2)⟩, ⟨1/2, x/2⟩]

variable {n : ℕ}

/-- Place one block per bit. Each block spends raw price 9r at amplitude
r = 1/(12n). For the empty vector no blocks are executed. -/
def book (signs : Fin n → Bool) : List Move :=
  (List.ofFn signs).flatMap (block (1/(12*n)))

theorem book_half (signs : Fin n → Bool) : ∀ c ∈ book signs, c.q = 1/2 := by
  intro c hc
  obtain ⟨b, _, h⟩ := List.mem_flatMap.mp hc
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem book_valid (signs : Fin n → Bool) : Valid (book signs) := by
  intro c hc
  rw [book_half signs c hc]
  norm_num

theorem book_separated (signs : Fin n → Bool) : ∀ c ∈ (book signs).tail, c.q < 1 := by
  intro c hc
  rw [book_half signs c (List.mem_of_mem_tail hc)]
  norm_num

theorem book_length (signs : Fin n → Bool) : (book signs).length = 3*n := by
  have aux (r : ℝ) (bs : List Bool) :
      (bs.flatMap (block r)).length = 3 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      change 3 + 3 * bs.length = _
      omega
  rw [book, aux, List.length_ofFn]

private theorem net (r : ℝ) (bs : List Bool) :
    ((bs.flatMap (block r)).map Move.d).sum = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp only [block, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

theorem book_net (signs : Fin n → Bool) : ((book signs).map Move.d).sum = 0 :=
  net _ _

private theorem mass (r : ℝ) (bs : List Bool) :
    ((bs.flatMap (block r)).map fun c => |c.d|).sum = bs.length * (3 * |r|) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    cases b <;> norm_num [block, abs_mul, abs_div] <;> ring

theorem book_price (signs : Fin n → Bool) :
    3 * ((book signs).map fun c => |c.d|).sum ≤ 3/4 := by
  rw [book, mass, List.length_ofFn, abs_of_nonneg (by positivity)]
  by_cases h : n = 0
  · norm_num [h]
  apply le_of_eq
  field_simp
  norm_num

private theorem block_zero (r : ℝ) (b : Bool) (s : Frame) (hx : s.x = 0) :
    (run s (block r b)).x = 0 := by
  simp only [block, run_cons, run_nil, step, hx]
  ring

private theorem block_bits {r : ℝ} (hr : 0 < r) (b : Bool) (s : Frame) (hx : s.x = 0) :
    signBits s (block r b) = [b] := by
  cases b <;> simp [block, signBits, step, hx, hr, hr.ne', not_lt_of_ge hr.le]
  all_goals ring_nf
  all_goals simp [hr.ne']

/-- Exactly one departure bit per block, in its original order. -/
theorem book_bits (signs : Fin n → Bool) :
    signBits rest (book signs) = List.ofFn signs := by
  have aux {r : ℝ} (hr : 0 < r) (bs : List Bool) (s : Frame) (hx : s.x = 0) :
      signBits s (bs.flatMap (block r)) = bs := by
    induction bs generalizing s with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons, signBits_append, block_bits hr b s hx, ih _ (block_zero _ _ _ hx)]
      rfl
  by_cases h : n = 0
  · subst n
    simp [book, signBits]
  exact aux (r := 1/(12*n)) (by positivity) _ rest rfl

theorem book_injective : Function.Injective (@book n) := by
  intro a b e
  apply List.ofFn_injective
  rw [← book_bits, ← book_bits, e]

private theorem returns (r : ℝ) (bs : List Bool) (s : Frame) (hx : s.x = 0) :
    (run s (bs.flatMap (block r))).x = 0 := by
  induction bs generalizing s with
  | nil => exact hx
  | cons b bs ih =>
    rw [List.flatMap_cons, run_append]
    exact ih _ (block_zero _ _ _ hx)

theorem book_x (signs : Fin n → Bool) : (run rest (book signs)).x = 0 :=
  returns _ _ rest rfl

private theorem trace_append (s : Frame) (cs ds : List Move) :
    trace s (cs ++ ds) = trace s cs ++ trace (run s cs) ds := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, trace, run_cons, ih]

/-- The post-kick amplitudes are r, −r, 0 or their negatives. Squares
and absolute values agree, so the next block starts in the same frame. -/
private theorem block_flip (s : Frame) (hx : s.x = 0) (r : ℝ) :
    trace s (block r true) = trace s (block r false) ∧
    run s (block r true) = run s (block r false) := by
  simp [block, trace, step, hx, neg_div]
  ring_nf
  simp

private theorem same (r : ℝ) (s : Frame) (hx : s.x = 0)
    (bs cs : List Bool) (len : bs.length = cs.length) :
    trace s (bs.flatMap (block r)) = trace s (cs.flatMap (block r)) ∧
    run s (bs.flatMap (block r)) = run s (cs.flatMap (block r)) := by
  induction bs generalizing s cs with
  | nil => cases cs <;> simp_all
  | cons b bs ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      have flip : trace s (block r b) = trace s (block r c) ∧
          run s (block r b) = run s (block r c) := by
        have ⟨t, f⟩ := block_flip s hx r
        cases b <;> cases c <;> simp [t, f]
      obtain ⟨t, f⟩ := ih _ (block_zero r c s hx) cs (by simpa using len)
      rw [List.flatMap_cons, List.flatMap_cons, trace_append, trace_append,
        run_append, run_append, flip.1, flip.2, t, f]
      exact ⟨rfl, rfl⟩

theorem book_trace (s t : Fin n → Bool) : trace rest (book s) = trace rest (book t) :=
  (same _ rest rfl (List.ofFn s) (List.ofFn t) (by simp)).1

theorem book_frame (s t : Fin n → Bool) : run rest (book s) = run rest (book t) :=
  (same _ rest rfl (List.ofFn s) (List.ofFn t) (by simp)).2

end
end APulso.Loops
