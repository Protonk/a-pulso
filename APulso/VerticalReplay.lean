import APulso.VerticalScale
import APulso.ReturnLimit

/-! Arrival and positivity in the two orientations, at every amplitude.
Bounds on the size of a response may still require small amplitudes. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
noncomputable section

/-- With the horizontal kick as planar datum, the background and
sustaining force are precisely the vertical inputs. -/
theorem transverse_all (a a' : ℝ → ℝ) (da : ∀ t, HasDerivAt a (a' t) t)
    (ca' : Continuous a') {s H : ℝ} (st : s ≤ H) (ε : ℝ) :
    ∃ v, Transverse a (a'+a) s H ε v ∧ 0 < observable (v H) := by
  have plane : Planar (kick ε).val := ⟨kick_plane ε,kick_flat ε⟩
  have gb : 0 < observable (kick ε) := by rw [kick_G]; exact Real.exp_pos _
  have diff : Vertical ((addKick (ux a s) (kick ε)).val - (kick ε).val) := by
    simpa only [addKick,add_sub_cancel_right] using x_vertical a s
  obtain ⟨v,jump,hv,tail⟩ := vertical_on plane gb diff (ux (a'+a)) st
    (x_force a a' da ca').continuousOn (fun x _ => x_vertical _ x)
  exact ⟨v,⟨hv,jump⟩,tail⟩

/-- The explicit parallel replay also has a global future at every clock. -/
theorem parallel_positive (a : ℝ → ℝ) (ε s t : ℝ) :
    0 < observable (addKick (uy a t) (carrier ε s t)) := by
  have plane : Planar (carrier ε s t).val := ⟨kick_plane _,kick_flat _⟩
  apply observable_pos_of_planar plane
  · rw [carrier,kick_G]; exact Real.exp_pos _
  simp only [addKick,add_sub_cancel_right]
  constructor
  · intro k hk
    apply Wave.rows_off
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> subst k <;> exact hk rfl
  · intro k
    simp only [uy,Wave.cosine,Wave.harmonic,Wave.rows]
    split_ifs <;> simp [yMode]
  · intro k
    simp only [uy,Wave.cosine,Wave.harmonic,Wave.rows]
    split_ifs <;> simp [yMode]

end
end APulso.Nine
