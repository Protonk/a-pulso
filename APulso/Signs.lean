import APulso.Replay

/-! A missing sign is needed only on departure from rest. With a nonzero
incoming amplitude the two recorded magnitudes determine the next kick.
This decoder uses exact real comparisons, including equality to zero. -/

namespace APulso.Replay
noncomputable section

/-- Write a bit only when a nonzero kick starts a new excursion. -/
def signBits (s : Frame) : List Move → List Bool
  | [] => []
  | c :: cs =>
    let bs := signBits (step s c) cs
    if s.x = 0 ∧ c.d ≠ 0 then decide (0 < c.d) :: bs else bs

theorem signBits_append (s : Frame) (cs ds : List Move) :
    signBits s (cs ++ ds) = signBits s cs ++ signBits (run s cs) ds := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, signBits, ih, run_cons]
    split <;> rfl

/-- Given prior signed amplitude x, gap factor q, kick size m and
outgoing magnitude y, recover the signed kick and the unread bits. -/
def readKick (x q m y : ℝ) (bs : List Bool) : ℝ × List Bool :=
  if x = 0 then
    if m = 0 then (0, bs)
    else (if bs.headD false then m else -m, bs.tail)
  else ((y ^ 2 - (q*x) ^ 2 - m ^ 2) / (2*q*x), bs)

theorem readKick_eq (x q d : ℝ) (bs : List Bool) (hq : 0 < q) :
    readKick x q |d| |q*x+d| (if x = 0 ∧ d ≠ 0 then decide (0 < d) :: bs else bs) =
      (d, bs) := by
  by_cases hx : x = 0
  · subst x
    rcases lt_trichotomy d 0 with hd | hd | hd
    · simp [readKick, hd.ne, abs_of_neg hd, not_lt_of_ge hd.le]
    · simp [readKick, hd]
    · simp [readKick, hd.ne', abs_of_pos hd, hd]
  · simp only [readKick, hx, if_false, false_and, sq_abs, Prod.mk.injEq, and_true]
    field_simp
    ring

/-- Only the first three entries of each trace row are needed. -/
def readTrace (x : ℝ) (bs : List Bool) : List (ℝ × ℝ × ℝ × ℝ × ℝ) → List Move
  | [] => []
  | (q,m,y,_,_) :: rows =>
    let k := readKick x q m y bs
    ⟨q, k.1⟩ :: readTrace (q*x + k.1) k.2 rows

/-- Any unused bits at the end of a message have no effect. -/
theorem readTrace_append (s : Frame) (cs : List Move) (v : Valid cs) (pad : List Bool) :
    readTrace s.x (signBits s cs ++ pad) (trace s cs) = cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨⟨hp, _⟩, hv⟩ := (valid_cons c cs).mp v
    simp only [trace, readTrace]
    have e : readKick s.x c.q |c.d| |(step s c).x| (signBits s (c :: cs) ++ pad) =
        (c.d, signBits (step s c) cs ++ pad) := by
      have e := readKick_eq s.x c.q c.d (signBits (step s c) cs ++ pad) hp
      rw [signBits]
      split
      · rename_i hs
        rw [if_pos hs] at e
        exact e
      · rename_i hs
        rw [if_neg hs] at e
        exact e
    rw [e]
    exact congrArg (c :: ·) (ih (step s c) hv)

/-- This works even for consecutive interventions at one physical time,
provided each intervention has its own trace row. -/
theorem readTrace_eq (s : Frame) (cs : List Move) (v : Valid cs) :
    readTrace s.x (signBits s cs) (trace s cs) = cs := by
  simpa only [List.append_nil] using readTrace_append s cs v []

/-- Send the departure bits in occurrence order and fill spare positions
with zeros. The receiver needs no count of departures in advance. -/
def message (n : ℕ) (s : Frame) (cs : List Move) : Fin n → Bool :=
  fun i => ((signBits s cs)[i.val]?).getD false

theorem readTrace_message {n : ℕ} (s : Frame) (cs : List Move) (v : Valid cs)
    (size : (signBits s cs).length ≤ n) :
    readTrace s.x (List.ofFn (message n s cs)) (trace s cs) = cs := by
  let bits := List.ofFn (message n s cs)
  have start : bits.take (signBits s cs).length = signBits s cs := by
    apply List.ext_getElem (by simp [bits, min_eq_left size])
    intro i _ hi
    rw [List.getElem_take, List.getElem_ofFn]
    simp [message, List.getElem?_eq_getElem hi]
  change readTrace s.x bits (trace s cs) = cs
  rw [← List.take_append_drop (signBits s cs).length bits, start]
  exact readTrace_append s cs v _

end
end APulso.Replay
