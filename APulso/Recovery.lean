import APulso.Replay

/-! Recovery from retrospective experiments at the scheduled kick times.
Use a single fixed nonzero extra amplitude in separate replays. A pair of
adjacent responses eliminates all interventions later than the pair. -/

namespace APulso.Replay
noncomputable section

/-- Each entry contains the public gap factor and the change of final loss
when adding z immediately after this intervention. Every trial starts
from the same unedited history. -/
def samples (s : Frame) (z : ℝ) : List Move → List (ℝ × ℝ)
  | [] => []
  | c :: cs =>
    let t := step s c
    (c.q, loss (run (insert t z) cs) - loss (run t cs)) :: samples t z cs

/-- The index names an occurrence, even if several kicks share a clock. -/
theorem sample_at (s : Frame) (z : ℝ) (p : List Move) (c : Move) (cs : List Move) :
    (samples s z (p ++ c :: cs))[p.length]? =
      some (c.q, loss (run s (p ++ c :: ⟨1,z⟩ :: cs)) - loss (run s (p ++ c :: cs))) := by
  induction p generalizing s with
  | nil => rfl
  | cons b p ih =>
    simp only [List.cons_append, samples, List.length_cons, List.getElem?_cons_succ, run_cons]
    exact ih (step s b)

/-- Remove the known quadratic part of the experiment. -/
def slope (z change : ℝ) := (change - z^2/2) / z

theorem slope_eq (s : Frame) (cs : List Move) {z : ℝ} (hz : z ≠ 0) :
    slope z (loss (run (insert s z) cs) - loss (run s cs)) = sensitivity s cs := by
  rw [slope, replay, add_sub_cancel_right, mul_div_cancel_left₀ _ hz]

/-- The later-kick contributions in neighboring sensitivities cancel. -/
theorem adjacent (s : Frame) (c : Move) (cs : List Move) :
    sensitivity s (c :: cs) - c.q * sensitivity (step s c) cs = (1 - c.q^2) * s.x := by
  dsimp [sensitivity, step, future]
  ring

/-- Recover the signed post-kick amplitude. At the last mark the
sensitivity itself is the amplitude. -/
def amplitude (z change : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => slope z change
  | (q,next) :: _ => (slope z change - q * slope z next) / (1 - q^2)

/-- The prior signed amplitude is known at the opening. -/
def decode (x z : ℝ) : List (ℝ × ℝ) → List Move
  | [] => []
  | (q,change) :: more =>
    let y := amplitude z change more
    ⟨q, y - q*x⟩ :: decode y z more

theorem amplitude_eq (s : Frame) (cs : List Move) {z : ℝ} (hz : z ≠ 0)
    (gaps : ∀ c ∈ cs, 0 < c.q ∧ c.q < 1) :
    amplitude z (loss (run (insert s z) cs) - loss (run s cs)) (samples s z cs) = s.x := by
  cases cs with
  | nil =>
    rw [samples, amplitude, slope_eq _ _ hz, sensitivity, future, add_zero]
  | cons c cs =>
    obtain ⟨hp, hq⟩ := gaps c List.mem_cons_self
    have hn : 1 - c.q ^ 2 ≠ 0 := by nlinarith
    rw [samples, amplitude, slope_eq _ _ hz, slope_eq _ _ hz, adjacent, mul_div_cancel_left₀ _ hn]

/-- On a valid schedule at distinct clocks the answers recover every signed
kick. The first intervention may be at the opening clock. -/
theorem decode_samples (s : Frame) (cs : List Move) {z : ℝ} (hz : z ≠ 0)
    (v : Valid cs) (sep : ∀ c ∈ cs.tail, c.q < 1) :
    decode s.x z (samples s z cs) = cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have vc := (valid_cons c cs).mp v |>.2
    have hv (d : Move) (hd : d ∈ cs) : 0 < d.q ∧ d.q < 1 := ⟨(vc d hd).1, sep d hd⟩
    have back : (step s c).x - c.q*s.x = c.d := add_sub_cancel_left _ _
    rw [samples, decode, amplitude_eq _ cs hz hv, back, ih (step s c) vc
      (fun d hd => sep d (List.mem_of_mem_tail hd))]

/-- The late question names one slot, counting from zero. Return only the
change in terminal loss. A missing slot has no answer. -/
def question (s : Frame) (z : ℝ) (cs : List Move) (i : ℕ) : Option ℝ :=
  (samples s z cs)[i]?.map Prod.snd

theorem samples_fst (s : Frame) (z : ℝ) (cs : List Move) :
    (samples s z cs).map Prod.fst = (trace s cs).map Prod.fst := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [samples, trace, List.map_cons, ih]

/-- Given the public clock data in the trace, equality of answers to
every choice of a single late slot forces equality of the schedules. -/
theorem eq_of_questions (s : Frame) {cs ds : List Move} {z : ℝ} (hz : z ≠ 0)
    (vc : Valid cs) (vd : Valid ds)
    (sc : ∀ c ∈ cs.tail, c.q < 1) (sd : ∀ c ∈ ds.tail, c.q < 1)
    (ht : trace s cs = trace s ds) (hq : question s z cs = question s z ds) : cs = ds := by
  have fst : (samples s z cs).map Prod.fst = (samples s z ds).map Prod.fst := by
    rw [samples_fst, samples_fst, ht]
  have snd : (samples s z cs).map Prod.snd = (samples s z ds).map Prod.snd := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    exact congrFun hq i
  have both := congrArg₂ List.zip fst snd
  rw [List.zip_map', List.zip_map'] at both
  change (samples s z cs).map id = (samples s z ds).map id at both
  rw [List.map_id, List.map_id] at both
  exact (decode_samples s cs hz vc sc).symm.trans
    ((congrArg (decode s.x z) both).trans (decode_samples s ds hz vd sd))

end
end APulso.Replay
