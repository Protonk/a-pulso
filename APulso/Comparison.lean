import APulso.Loops
import APulso.Recovery

/-! A comparison at one marked kick reads one hidden sign. Insert half
the loop amplitude just after that kick and replay all later kicks.
The sign of the resulting loss change survives a quantitative error. -/

namespace APulso.Loops
open APulso.Replay
noncomputable section

/-- A whole loop discounts the remaining response by 1/8. -/
private theorem future_block (r : ℝ) (b : Bool) (cs : List Move) :
    future (block r b ++ cs) =
      3 * (if b then r else -r) / 16 + future cs / 8 := by
  simp only [block, List.cons_append, List.nil_append, future]
  ring

private theorem later_bound {r : ℝ} (hr : 0 < r) (bs : List Bool) :
    |future (bs.flatMap (block r))| ≤ 3*r/14 := by
  induction bs with
  | nil => simp only [List.flatMap_nil, future, abs_zero]; positivity
  | cons b bs ih =>
    rw [List.flatMap_cons, future_block]
    obtain ⟨lo, hi⟩ := abs_le.mp ih
    cases b <;> norm_num [abs_le] <;> constructor <;> linarith

/-- At the first kick the two remaining kicks of this block leave a
sensitivity of ±3r/8. The later blocks enter with factor 1/4. -/
private theorem first_response (r : ℝ) (s : Frame) (hx : s.x = 0)
    (b : Bool) (cs : List Move) :
    question s (r/2) (block r b ++ cs) 0 =
      some (r/2 * (3 * (if b then r else -r) / 8 + future cs / 4) + (r/2)^2/2) := by
  simp only [block, List.cons_append, List.nil_append, question, samples,
    List.getElem?_cons_zero, Option.map_some, replay, sensitivity, step, hx, future]
  congr 1
  ring

private theorem skip_block (s : Frame) (z r : ℝ) (b : Bool) (cs : List Move) (i : ℕ) :
    question s z (block r b ++ cs) (3*i + 3) =
      question (run s (block r b)) z cs (3*i) := by
  rfl

private theorem margin_at {r : ℝ} (hr : 0 < r) (bs : List Bool)
    (i : ℕ) (h : i < bs.length) (s : Frame) (hx : s.x = 0) :
    ∃ Δ : ℝ, question s (r/2) (bs.flatMap (block r)) (3*i) = some Δ ∧
      |Δ| ≤ 19*r^2/56 ∧
      (if bs[i] then r^2/28 ≤ Δ else Δ ≤ -r^2/28) := by
  induction bs generalizing s i with
  | nil => simp at h
  | cons b bs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero, first_response r s hx, List.getElem_cons_zero]
      refine ⟨_, rfl, ?_⟩
      obtain ⟨lo, hi⟩ := abs_le.mp (later_bound hr bs)
      have a := mul_le_mul_of_nonneg_left lo hr.le
      have bnd := mul_le_mul_of_nonneg_left hi hr.le
      cases b <;> norm_num [abs_le] <;> constructor <;>
        first | constructor <;> nlinarith | nlinarith
    | succ i =>
      rw [Nat.mul_succ, skip_block, List.getElem_cons_succ]
      apply ih i (by simpa using h)
      simp only [block, run_cons, run_nil, step, hx]
      ring

variable {n : ℕ}

/-- Slot 3j is the first kick of loop j, counting from zero. The same
positive insertion separates the signs regardless of the other bits. -/
theorem comparison_margin (signs : Fin n → Bool) (j : Fin n) :
    ∃ Δ : ℝ, question rest (1/(24*n)) (book signs) (3*j.val) = some Δ ∧
      |Δ| ≤ 19*(1/(12*n) : ℝ)^2/56 ∧
      (if signs j then (1/(12*n) : ℝ)^2/28 ≤ Δ else Δ ≤ -(1/(12*n) : ℝ)^2/28) := by
  have hn := j.pos
  have hj : j.val < (List.ofFn signs).length := by simp
  rw [show (1:ℝ)/(24*n) = (1/(12*n))/2 by ring]
  simpa only [book, List.getElem_ofFn] using
    margin_at (r := 1/(12*n)) (by positivity) (List.ofFn signs) j.val hj rest rfl

/-- The intervention improves the final discounted reading exactly when
the marked loop starts with a negative kick. -/
theorem improves_iff (signs : Fin n → Bool) (j : Fin n) :
    (∃ Δ : ℝ, question rest (1/(24*n)) (book signs) (3*j.val) = some Δ ∧ Δ < 0) ↔
      signs j = false := by
  obtain ⟨Δ, hq, _, h⟩ := comparison_margin signs j
  have hn := j.pos
  have margin : 0 < (1/(12*n) : ℝ)^2/28 := by positivity
  rw [hq]
  cases e : signs j <;> simp [e] at h margin ⊢ <;> linarith

end
end APulso.Loops
