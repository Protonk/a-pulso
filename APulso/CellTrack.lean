import APulso.Cell
import APulso.TrackCoast

/-! The force impulse accumulated since c is still missing throughout
the cell. Its eventual delivery restores the reference field exactly.
An intervening jump changes neither the anchor nor the amount owed. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set MeasureTheory Real
noncomputable section
variable {v u P : ℝ → State} {f : ℝ → Coeffs} {L U H F M h c s t : ℝ}

theorem arcWeight_pos (v : ℝ → State) (s t : ℝ) : 0 < arcWeight v s t := exp_pos _

theorem arcWeight_le_one (v : ℝ → State) (st : s ≤ t) : arcWeight v s t ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (intervalIntegral.integral_nonneg st
    (fun _ _ => sq_nonneg _)))

@[simp] theorem arcWeight_self (v : ℝ → State) (s : ℝ) : arcWeight v s s = 1 := by
  simp [arcWeight]

theorem Arc.weight_mul (hv : Arc v f L U) (lo : L ≤ c) (cs : c ≤ s)
    (st : s ≤ t) (hi : t ≤ U) : arcWeight v c s * arcWeight v s t = arcWeight v c t := by
  have cont : ContinuousOn (fun x => wiener (v x).val ^ 2) (Icc L U) :=
    (path_masses hv.regular (fun x _ => (v x).property.1.1)
    (fun _ _ _ => rfl)).2.1.pow 2
  rw [arcWeight,arcWeight,arcWeight,← exp_add,← neg_add,
    intervalIntegral.integral_add_adjacent_intervals
      ((cont.mono (Icc_subset_Icc lo (st.trans hi))).intervalIntegrable_of_Icc cs)
      ((cont.mono (Icc_subset_Icc (lo.trans cs) hi)).intervalIntegrable_of_Icc st)]

@[simp] theorem offset_left (v P : ℝ → State) (s : ℝ) : offset v P s s = v s :=
  Subtype.ext (by simp [offset,stateDifference])

@[simp] theorem offset_close (v P : ℝ → State) (c t : ℝ) :
    addKick (offset v P c t) (stateDifference (P t) (P c)) = v t :=
  Subtype.ext (sub_add_cancel _ _)

theorem offset_jump (P : ℝ → State) (c : ℝ) {d : State} (jump : u s = addKick (v s) d) :
    addKick (offset v P c s) d = offset u P c s := by
  apply Subtype.ext
  simp only [addKick,offset,jump,stateDifference]
  abel

/-- Cost on a segment of duration x with maximum cell length h. -/
def meshError (H F M h x : ℝ) := 5 * (cellRate H F M * h) * x

theorem meshError_join (H F M h s t : ℝ) :
    meshError H F M h s + meshError H F M h (t-s) = meshError H F M h t := by
  unfold meshError
  ring

theorem Arc.track_segment (hv : Arc v f L U) (data : Input f P H F)
    (mass : ∀ x ∈ Icc L U, wiener (v x).val ≤ M)
    (hc : 0 ≤ c) (hcs : c ≤ s) (hL : L ≤ s) (hst : s ≤ t) (hU : t ≤ U)
    (ht : t ≤ H) (short : t-c ≤ h) :
    Tracks [.coast (t-s)] (offset v P c s) (offset v P c t) (arcWeight v s t)
      (meshError H F M h (t-s)) := by
  obtain ⟨ρ,forced⟩ := hv.segment_forced data mass hc hcs hL hst hU ht short
  have gap := hv.segment_gap data mass hc hcs hL hst hU ht short
  have track := forced.tracks_coast (sub_nonneg.mpr hst)
    (arcWeight_pos _ _ _) (arcWeight_le_one v hst) gap
  simpa only [segment,add_zero,add_sub_cancel,meshError] using track

theorem Arc.track_cell (hv : Arc v f L U) (data : Input f P H F)
    (mass : ∀ x ∈ Icc L U, wiener (v x).val ≤ M)
    (hc : 0 ≤ c) (lo : L ≤ c) (ct : c ≤ t) (hi : t ≤ U)
    (ht : t ≤ H) (short : t-c ≤ h) :
    Tracks [.coast (t-c),.kick (stateDifference (P t) (P c))] (v c) (v t)
      (arcWeight v c t) (meshError H F M h (t-c)) := by
  have part := hv.track_segment data mass hc le_rfl lo ct hi ht short
  simpa only [offset_left,offset_close,mul_one,add_zero,List.singleton_append]
    using part.append (Tracks.kick _ (stateDifference (P t) (P c)))

end
end APulso
