import APulso.Replay

/-! Reciprocity on a fixed schedule of clocks. The response includes
the unforced future beyond the last intervention. -/

namespace APulso.Replay
noncomputable section

/-- Weight the second schedule's successive insertion sensitivities by
the signed kicks of the first. Only matched clocks are used below. -/
def pairing (s : Frame) : List Move → List Move → ℝ
  | c :: cs, d :: ds =>
    c.d * sensitivity (step s d) ds + pairing (step s d) cs ds
  | _, _ => 0

/-- The only asymmetry comes from the two opening velocities. -/
theorem pairing_sub (s t : Frame) (cs ds : List Move) (clock : cs.map Move.q = ds.map Move.q) :
    pairing s cs ds - pairing t ds cs = s.x * future cs - t.x * future ds := by
  induction cs generalizing s t ds with
  | nil =>
    cases ds
    · simp [pairing, future]
    · simp at clock
  | cons c cs ih =>
    cases ds with
    | nil => simp at clock
    | cons d ds =>
      obtain ⟨eq,tail⟩ := List.cons.inj clock
      have e := ih (step s d) (step t c) ds tail
      simp only [pairing]
      dsimp only [sensitivity, step, future] at e ⊢
      rw [eq] at e ⊢
      linarith only [e]

theorem reciprocity (cs ds : List Move) (clock : cs.map Move.q = ds.map Move.q) :
    pairing rest cs ds = pairing rest ds cs := by
  apply sub_eq_zero.mp
  rw [pairing_sub _ _ _ _ clock]
  simp [rest]

theorem pairing_self (s : Frame) (cs : List Move) :
    pairing s cs cs = 2 * (loss (run s cs) - loss s) - s.x * future cs := by
  induction cs generalizing s with
  | nil => simp [pairing, future]
  | cons c cs ih =>
    rw [pairing, run_cons, ih]
    have e := loss_step s c
    dsimp only [sensitivity, future, step] at e ⊢
    linarith only [e]

/-- Starting from rest the schedule paired with itself gives twice the
negative logarithm of the discounted switch-off reading. -/
theorem twice_loss (cs : List Move) :
    pairing rest cs cs = 2 * loss (run rest cs) := by
  rw [pairing_self]
  simp [rest, loss]

end
end APulso.Replay
