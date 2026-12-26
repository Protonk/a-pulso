import APulso.Recovery
import APulso.Response
import APulso.ShearHistory

/-! The public record and retrospective experiment for actual shear histories. -/

namespace APulso.Shear
open APulso.Replay Toromi.Lifetime
noncomputable section
variable {N : ℕ} (h : 0 < N)

/-- Keep the entire scalar trace, signed net impulse and the answer to
every proposed continuation, including the empty one. -/
def record (cs : List Move) (v : Valid cs) :=
  let w := execute h cs v
  (trace rest cs, w.impulse, w.future)

def terminalQ (cs : List Move) (v : Valid cs) : ℝ :=
  (execute h cs v).weight * observable (wave h (run rest cs).x)

/-- The negative logarithm of the actual discounted reading. -/
def terminalLoss (cs : List Move) (v : Valid cs) : ℝ :=
  -Real.log (terminalQ h cs v)

theorem terminalLoss_eq (cs : List Move) (v : Valid cs) :
    terminalLoss h cs v = loss (run rest cs) := by
  rw [terminalLoss, terminalQ, execute_reading, Real.log_exp, neg_neg]

theorem valid_insert (p : List Move) (c : Move) (cs : List Move) (z : ℝ)
    (v : Valid (p ++ c :: cs)) : Valid (p ++ c :: ⟨1,z⟩ :: cs) := by
  simpa using v

/-- A sample can be obtained from a pair of Toromi runs with identical
timings. The extra kick occurs immediately after the named intervention. -/
theorem sample_at (p : List Move) (c : Move) (cs : List Move) (z : ℝ)
    (v : Valid (p ++ c :: cs)) :
    (samples rest z (p ++ c :: cs))[p.length]? =
      some (c.q, terminalLoss h _ (valid_insert p c cs z v) - terminalLoss h _ v) := by
  rw [terminalLoss_eq, terminalLoss_eq, Replay.sample_at]

/-- A negative sample says precisely that the inserted kick would have
improved the final discounted switch-off reading. -/
theorem improves_iff (p : List Move) (c : Move) (cs : List Move) (z : ℝ)
    (v : Valid (p ++ c :: cs)) :
    (∃ δ, question rest z (p ++ c :: cs) p.length = some δ ∧ δ < 0) ↔
      terminalQ h _ v < terminalQ h _ (valid_insert p c cs z v) := by
  simp only [question, sample_at h p c cs z v, Option.map_some, Option.some.injEq,
    exists_eq_left', sub_neg, terminalLoss_eq, terminalQ, execute_reading,
    Real.exp_lt_exp, neg_lt_neg_iff]

/-- Add one zero-duration kick after slot i (or at the end if i is out
of range). The comparison below requires the named slot to exist. -/
def insertAfter (cs : List Move) (i : ℕ) (z : ℝ) : List Move :=
  cs.take (i+1) ++ ⟨1,z⟩ :: cs.drop (i+1)

theorem insertAfter_valid {cs : List Move} (v : Valid cs) (i : ℕ) (z : ℝ) :
    Valid (insertAfter cs i z) := by
  have hcs : Valid (cs.take (i+1) ++ cs.drop (i+1)) := by
    rw [List.take_append_drop]; exact v
  simpa only [insertAfter, valid_append, valid_cons, zero_lt_one, le_refl, and_self,
    true_and] using hcs

theorem slot_iff {cs : List Move} (v : Valid cs) {i : ℕ} (hi : i < cs.length) (z : ℝ) :
    (∃ δ, question rest z cs i = some δ ∧ δ < 0) ↔
      terminalQ h cs v < terminalQ h _ (insertAfter_valid v i z) := by
  obtain ⟨p,c,t,rfl,rfl⟩ : ∃ p c t, cs = p ++ c :: t ∧ i = p.length := by
    refine ⟨cs.take i, cs[i], cs.drop (i+1), ?_, ?_⟩
    · rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    · rw [List.length_take, min_eq_left hi.le]
  have atCut : insertAfter (p ++ c :: t) p.length z = p ++ c :: ⟨1,z⟩ :: t := by
    simp [insertAfter, List.take_length_add_append, List.drop_length_add_append]
  simpa only [atCut] using improves_iff h p c t z v

end
end APulso.Shear
