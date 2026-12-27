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

/-- Three tests for exact return to the horizontal shear. These are for
an attained transverse replay, with any profile, kick and assigned heights.
Equality of fresh readings is decisive here because every remaining
difference from the shear is vertical. -/
theorem terminal_tests {b g : ℝ → ℝ} {s H ε : ℝ}
    (hv : Transverse b g s H ε v) (st : s ≤ H) (Z : ℝ → ℝ) :
    let X := fun r : ℝ => r + ε*(1-exp (s-H))*cos r
    ((∀ m, row (v H) m = 0) ↔ v H = carrier ε s H) ∧
    ((∀ r ∈ Icc (-π/2) (3*π/2), (velocity (v H).val 2 ![X r,r,Z r]).re = 0) ↔
      v H = carrier ε s H) ∧
    (observable (v H) = observable (carrier ε s H) ↔ v H = carrier ε s H) := by
  intro X
  have sh := shape hv st
  have gap := vertical_replay hv.path hv.jump H (right_mem_Icc.mpr st)
  have rows : (∀ m, row (v H) m = 0) ↔ v H = carrier ε s H := by
    constructor
    · intro quiet
      apply Subtype.ext
      ext k j
      fin_cases j
      · exact sub_eq_zero.mp (gap.first k)
      · exact sub_eq_zero.mp (gap.second k)
      · exact (sh.flat_of_rows quiet k).trans (kick_flat _ k).symm
    · intro eq m
      rw [eq,row,carrier,kick_flat]
  refine ⟨rows,⟨?_,?_⟩,⟨?_,congrArg observable⟩⟩
  · intro quiet
    apply rows.mp
    by_contra! hit
    obtain ⟨r,hr,_,up⟩ := sh.opposite (ε*(1-exp (s-H))) hit
    exact (up (Z r) 0).1.ne' (quiet r hr)
  · intro eq r _
    simp [eq,carrier,velocity,series,kick_flat]
  · intro same
    by_contra ne
    exact (observable_lt_of_planar (a := v H) (b := carrier ε s H)
      (by rw [carrier,kick_G]; exact exp_pos _) (kick_plane _) (kick_flat _) gap ne).ne same

/-- The thread test with an arbitrary push time and profile. The
horizontal location is the integral of the carrier from s to H.
As the velocity is independent of height, this includes the actual
tracer heights regardless of their history. -/
theorem profile_opposite {b b' : ℝ → ℝ} {s H : ℝ}
    (db : ∀ t, HasDerivAt b (b' t) t) (hH : b H = 0)
    (st : s < H) (short : 19*(H-s)^2 < 8)
    (pos : ∀ t ∈ Icc s H, 0 ≤ b t) (hit : ∃ t ∈ Ico s H, 0 < b t)
    (hv : Transverse b (b'+b) s H 4 v) :
    let X := fun r : ℝ => r + 4*(1-exp (s-H))*cos r
    ∃ r ∈ Icc (-π/2) (3*π/2), π-r ∈ Icc (-π/2) (3*π/2) ∧
      ∀ z w : ℝ, 0 < (velocity (v H).val 2 ![X r,r,z]).re ∧
        (velocity (v H).val 2 ![X (π-r),π-r,w]).re = -(velocity (v H).val 2 ![X r,r,z]).re :=
  (shape hv st.le).opposite _ (four_survives db hH st short pos hit hv)

/-- At every attained time the two reflected labels have opposite
vertical velocities. The argument also applies before switch-off. -/
theorem rise_mirror {b g : ℝ → ℝ} (hv : Transverse b g (1/2) T 4 v)
    (r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) : rise v (π-r) t = -rise v r t := by
  have path : Transverse b g (1/2) t 4 v := ⟨hv.path.restrict le_rfl ht.2,hv.jump⟩
  rw [rise_eq hv _ _ ht, rise_eq hv _ _ ht]
  exact blue_mirror (shape path ht.1) r

/-- With arbitrary push heights the sum of the pair stays constant. -/
theorem tracer_pair {b g : ℝ → ℝ} (hv : Transverse b g (1/2) T 4 v)
    (z w r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) :
    tracer v z r t 2 + tracer v w (π-r) t 2 = z + w := by
  have e : (∫ u in (1/2:ℝ)..t, rise v (π-r) u) = -(∫ u in (1/2:ℝ)..t, rise v r u) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun u hu => rise_mirror hv r u ⟨hu.1,hu.2.trans ht.2⟩
  change (z + ∫ u in (1/2:ℝ)..t, rise v r u) + (w + ∫ u in (1/2:ℝ)..t, rise v (π-r) u) = _
  rw [e]
  ring

/-- The other half of the blue film can be recovered by reflection. -/
theorem height_mirror (hv : Transverse a (a'+a) (1/2) T 4 v)
    (r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) :
    blue v (π-r) t 2 = -blue v r t 2 := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact (tracer_pair hv (P (1/2)*cos r) (P (1/2)*cos (π-r)) r t ht).trans
    (by rw [cos_pi_sub]; ring)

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
