import APulso.Clock

/-! The writer knows a family of possible interventions. Both the kick
and its position are disclosed to the reader only after the handoff. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section

/-- A finite set of representatives in the allowed family suffices at
one resolution. The reader needs the representative's index and the
clock. The writer sends a single message before learning either. -/
theorem catalogue_memory {H D J : Type*} [Fintype J] {a : State} {endState : H → State}
    (w : ∀ h, History a (endState h)) (kick : D → State)
    (rep : J → D) (pick : D → J) {T m ε : ℝ}
    (hm : 0 < m) (he : 0 < ε) (duration : ∀ h, (w h).elapsed ≤ T)
    (margin : ∀ h z, (w h).room (kick z) m)
    (cover : ∀ z, 3 * minusOne ((kick z).val - (kick (rep (pick z))).val) ≤ m * (ε/2)) :
    ReadAt (fun h (q : D × ℕ) => (pick q.1, ((w h).stamp q.2).1))
      (fun h q => (w h).contrast (kick q.1) q.2) ε
      (∑ j, clockBits (kick (rep j)) T m (ε/2)) := by
  classical
  let size := fun j => clockBits (kick (rep j)) T m (ε/2)
  have schemes := fun j => clock_memory w (kick (rep j)) hm (half_pos he) duration
    (fun h => margin h (rep j))
  unfold ReadAt at schemes
  choose send read ok using schemes
  let M := ∀ j, Fin (size j) → Bool
  let useTable (msg : M) (key : J × ℝ) :=
    read key.1 (msg key.1) (clockBin (kick (rep key.1)) T m (ε/2) key.2)
  apply readAt_of_finite (M := M) (fun h j => send j h) useTable
  · rintro h ⟨z,i⟩
    have close : |(w h).contrast (kick z) i - (w h).contrast (kick (rep (pick z))) i| ≤ ε/2 := by
      apply ((margin h z).contrast_move (margin h (rep (pick z))) hm i).trans
      rw [one_div, inv_mul_le_iff₀ hm]
      exact cover z
    rw [abs_sub_comm] at close
    exact (abs_sub_le _ _ _).trans ((add_le_add (ok (pick z) h i) close).trans
      (le_of_eq (add_halves ε)))
  · unfold M
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, size, le_refl]

end
end APulso.History
