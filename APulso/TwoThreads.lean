import APulso.ThreadMotion
import APulso.ThreadSeparation
import APulso.ThreadStrip
import APulso.ThreadTrace
import APulso.CoastReplay

/-! Switch off the two drives at the old finishing time. The same
transverse replay witnesses both the loss in the fresh lifetime reading
and the subsequent rise and fall of two labels in the displayed period. -/

namespace APulso.Thread
open Nine Toromi Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Lifetime
open Set Real
noncomputable section

variable {T : ℝ} {v : ℝ → State}

/-- At every attained time the two reflected labels have opposite
vertical velocities. The argument also applies before switch-off. -/
theorem rise_mirror (hv : Transverse a (a'+a) (1/2) T 4 v)
    (r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) : rise v (π-r) t = -rise v r t := by
  have path : Transverse a (a'+a) (1/2) t 4 v := ⟨hv.path.restrict le_rfl ht.2,hv.jump⟩
  rw [rise_eq hv _ _ ht, rise_eq hv _ _ ht]
  exact blue_mirror (shape path ht.1) r

/-- The other half of the blue film can be recovered by reflection. -/
theorem height_mirror (hv : Transverse a (a'+a) (1/2) T 4 v)
    (r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) :
    blue v (π-r) t 2 = -blue v r t 2 := by
  have e : (∫ u in (1/2:ℝ)..t, rise v (π-r) u) = -(∫ u in (1/2:ℝ)..t, rise v r u) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun u hu => rise_mirror hv r u ⟨hu.1,hu.2.trans ht.2⟩
  change P (1/2) * cos (π-r) + (∫ u in (1/2:ℝ)..t, rise v (π-r) u) =
    -(P (1/2) * cos r + ∫ u in (1/2:ℝ)..t, rise v r u)
  rw [e,cos_pi_sub]
  ring

/-- For the early cut the fresh reading at release and the fresh reading
at the old finish use the same unforced shear with two different clocks. -/
theorem early_readings :
    observable (earlyFlow (1/2)) = exp (-8) ∧
    observable (earlyFlow 1) = observable (goldFlow 1) ∧
    observable (earlyFlow 1) = exp (-8 / exp 1) := by
  refine ⟨?_,congrArg observable (same_velocity le_rfl).symm,gold_reading⟩
  rw [earlyFlow,carrier_start,kick_G]
  norm_num

/-- The marker result applies to every transverse replay, including one
already continued through an arbitrary interval after switch-off. -/
theorem at_switch (hv : Transverse a (a'+a) (1/2) T 4 v) (ht : 1 ≤ T) :
    0 < observable (v 1) ∧ observable (v 1) < observable (goldFlow 1) ∧
    observable (goldFlow 1) = exp (-8 / exp 1) ∧
    ∃ r ∈ Icc (-π/2) (3*π/2), π-r ∈ Icc (-π/2) (3*π/2) ∧
      0 < (velocity (v 1).val 2 (blue v r 1)).re ∧
      (velocity (v 1).val 2 (blue v (π-r) 1)).re = -(velocity (v 1).val 2 (blue v r 1)).re := by
  obtain ⟨u,w,jump,path,_,_,_,gold,finish,hit,_,pos,less,_⟩ := separation.replay
  have short : Transverse a (a'+a) (1/2) 1 4 v := ⟨hv.path.restrict le_rfl ht,hv.jump⟩
  have same : u 1 = v 1 :=
    path.unique short.path (jump.trans hv.jump.symm) (by norm_num : (1:ℝ) ∈ Icc (1/2) 1)
  rw [same] at pos less hit
  change w = goldFlow at gold
  rw [gold] at less finish
  exact ⟨pos,less,finish ▸ gold_reading,blue_opposite (shape short (by norm_num)) hit⟩

theorem blue_coast (hv : Transverse a (a'+a) (1/2) T 4 v) : Arc v 0 1 T := by
  apply (hv.path.restrict (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl).changeForce
  exact fun _ hx => (rest (after hx.1).2.2).1

theorem gold_coast (T : ℝ) : Arc goldFlow 0 1 T := by
  apply ((gold_arc T).restrict (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl).changeForce
  exact fun _ hx => (rest (after hx.1).2.2).2

/-- For any requested film length beyond the old finishing time, the
blue and gold runs reach it. At time one their two fresh readings are
positive and strictly ordered. From that instant through some positive
interval two blue labels move vertically in opposite directions and
every gold label stays in its original plane. -/
theorem two_threads (ht : 1 < T) :
    ∃ v, Transverse a (a'+a) (1/2) T 4 v ∧ Arc v 0 1 T ∧ Arc goldFlow 0 1 T ∧
      0 < observable (v 1) ∧ observable (v 1) < observable (goldFlow 1) ∧
      observable (goldFlow 1) = exp (-8 / exp 1) ∧
      (∀ r, ∀ t ∈ Icc 1 T, gold r t 2 = 0) ∧
      ∃ r ∈ Icc (-π/2) (3*π/2), π-r ∈ Icc (-π/2) (3*π/2) ∧
        ∃ b ∈ Ioo 1 T, ∀ t ∈ Icc 1 b,
          0 < deriv (fun u => blue v r u 2) t ∧ deriv (fun u => blue v (π-r) u 2) t < 0 := by
  obtain ⟨u,path,_⟩ := transverse_all a a' a_deriv a'_cont (by linarith : 1/2 ≤ T) 4
  obtain ⟨pos,less,value,r,hr,rev,up,down⟩ := at_switch path ht.le
  refine ⟨u,path,blue_coast path,gold_coast T,pos,less,value,?_,r,hr,rev,
    persists path ht r up (down.trans_lt (neg_lt_zero.mpr up))⟩
  exact fun r _ h => (different_heights r h.1).2.2.1

end
end APulso.Thread
