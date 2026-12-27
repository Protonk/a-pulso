import APulso.TracerPair
import APulso.ThreadLights
import APulso.ThreadDeparture

/-! The labels of the original crest and trough. The velocity at switch-off is
computed along their transported positions. The proof compares the actual
flow to the direct response in the full, infinite system. -/

namespace APulso.Thread
open Nine Toromi Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Lifetime
open Set Real Filter
open scoped Topology
noncomputable section

variable {T : ℝ} {q : ℝ → State}

/-- At the original trough and crest the vertical speeds exceed one
in opposite directions when the drives are switched off. -/
theorem markers (hq : Transverse a (a'+a) (1/2) T 4 q) (ht : 1 ≤ T) :
    1 < (velocity (q 1).val 2 (blue q 0 1)).re ∧
    (velocity (q 1).val 2 (blue q π 1)).re < -1 := by
  have path : Transverse a (a'+a) (1/2) 1 4 q := ⟨hq.path.restrict le_rfl ht, hq.jump⟩
  exact lights_of_departure path (departure_bound path)

/-- In a neighborhood of switch-off the marked *height derivatives*
are opposite. The strict unit bound holds on both sides of the join. -/
theorem marked_window (hq : Transverse a (a'+a) (1/2) T 4 q) (ht : 1 < T) :
    ∀ᶠ t in 𝓝 (1 : ℝ), 1 < deriv (fun u => blue q 0 u 2) t ∧
      deriv (fun u => blue q π u 2) t = -deriv (fun u => blue q 0 u 2) t := by
  have left : (1/2:ℝ) < 1 := by norm_num
  have fast := (markers hq ht.le).1
  rw [← rise_eq hq _ _ ⟨left.le,ht.le⟩] at fast
  have cont := (rise_cont hq 0).continuousAt (Icc_mem_nhds left ht)
  filter_upwards [Ioo_mem_nhds left ht,cont.tendsto.eventually_const_lt fast] with t mid up
  have inside := Ioo_subset_Icc_self mid
  have d (r : ℝ) := ((blue_rise hq r t inside).hasDerivAt (Icc_mem_nhds mid.1 mid.2)).deriv
  rw [d,d]
  exact ⟨up,by simpa only [sub_zero] using rise_mirror hq 0 t inside⟩

/-- Both marked particles continue in those directions on a nonempty
interval of the unforced coast. The same replay supplies the two
measurements and the comparison of fresh lifetime readings. -/
theorem marked_coast (ht : 1 < T) :
    ∃ q, Transverse a (a'+a) (1/2) T 4 q ∧ Arc q 0 1 T ∧ Arc goldFlow 0 1 T ∧
      0 < observable (q 1) ∧ observable (q 1) < observable (goldFlow 1) ∧
      observable (goldFlow 1) = exp (-8 / exp 1) ∧
      (∀ r, ∀ t ∈ Icc 1 T, gold r t 2 = 0) ∧
      ∃ b ∈ Ioo 1 T, ∀ t ∈ Icc 1 b,
        0 < deriv (fun u => blue q 0 u 2) t ∧ deriv (fun u => blue q π u 2) t < 0 := by
  obtain ⟨w,path,blueArc,goldArc,pos,less,value,plane,_⟩ := paired_replay ht
  obtain ⟨up,down⟩ := markers path ht.le
  refine ⟨w,path,blueArc,goldArc,pos,less,value,plane,?_⟩
  simpa only [sub_zero] using persists path ht 0 (zero_lt_one.trans up)
    (by rw [sub_zero]; exact down.trans (by norm_num))

end
end APulso.Thread
