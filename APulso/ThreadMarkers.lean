import APulso.TwoThreads
import APulso.ThreadLights
import APulso.ThreadDeparture

/-! The two marked labels of the film. The velocity at switch-off is
computed along their transported positions. The proof compares the actual
flow to the direct response in the full, infinite system. -/

namespace APulso.Thread
open Nine Toromi Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Lifetime
open Set Real
noncomputable section

variable {T : ℝ} {q : ℝ → State}

/-- At the original trough and crest the vertical speeds exceed one
in opposite directions when the drives are switched off. -/
theorem markers (hq : Transverse a (a'+a) (1/2) T 4 q) (ht : 1 ≤ T) :
    1 < (velocity (q 1).val 2 (blue q 0 1)).re ∧
    (velocity (q 1).val 2 (blue q π 1)).re < -1 := by
  have path : Transverse a (a'+a) (1/2) 1 4 q := ⟨hq.path.restrict le_rfl ht, hq.jump⟩
  exact lights_of_departure path (departure_bound path)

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
  obtain ⟨w,path,blueArc,goldArc,pos,less,value,plane,_⟩ := two_threads ht
  obtain ⟨up,down⟩ := markers path ht.le
  refine ⟨w,path,blueArc,goldArc,pos,less,value,plane,?_⟩
  simpa only [sub_zero] using persists path ht 0 (zero_lt_one.trans up)
    (by rw [sub_zero]; exact down.trans (by norm_num))

end
end APulso.Thread
