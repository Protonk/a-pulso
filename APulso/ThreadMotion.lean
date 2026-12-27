import APulso.ThreadLabels
import APulso.CoastReplay

/-! Evaluate a strong path along a moving point and integrate its
vertical component. The blue path samples the actual transverse replay. -/

namespace APulso.Thread
open Nine Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Lifetime Real Set Filter
open scoped Topology
noncomputable section

/-- Joint continuity of the observed velocity along a continuous moving
probe, using the uniform evaluation bound at the moving point. -/
theorem sample_cont {v : ℝ → State} {f : ℝ → Coeffs} {s T : ℝ} (hv : Arc v f s T)
    {X : ℝ → Point} (hX : Continuous X) (j : Fin 3) :
    ContinuousOn (fun t => velocity (v t).val j (X t)) (Icc s T) := by
  intro t ht
  have fixed : Continuous (fun u => velocity (v t).val j (X u)) := by
    refine continuous_tsum ?_ (sum_component (v t) j) ?_
    · intro k
      unfold character angle
      fun_prop
    · intro k u
      simp [unit]
  have small : Tendsto (fun u => velocity (v u).val j (X u) - velocity (v t).val j (X u))
      (𝓝[Icc s T] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hv.regular t ht).tendsto).const_mul 8
    rw [mul_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) h
    rw [← TorusTime.evaluates, ← TorusTime.evaluates, ← map_sub]
    exact (TorusTime.evaluation _ _).le_of_opNorm_le (TorusTime.evaluation_bound _ _) _
  simpa [ContinuousWithinAt] using small.add (fixed.continuousWithinAt (x := t) (s := Icc s T)).tendsto

/-- The height integral along the common horizontal trajectory uses the
same velocity at every height. -/
theorem height_independent {u : State} {b : ℝ} (hv : Vertical (u.val - (kick b).val))
    (x y z : ℝ) : velocity u.val 2 ![x,y,z] = velocity u.val 2 ![x,y,0] := by
  apply tsum_congr
  intro k
  by_cases hz : k.2.2 = 0
  · simp [character,angle,Fin.sum_univ_three,vector,hz]
  have zero := hv.plane k hz
  rw [Pi.sub_apply,kick_plane _ _ hz,sub_zero] at zero
  simp [zero]

private theorem height_deriv {b : ℝ → ℝ} {s T t : ℝ}
    (cont : ContinuousOn b (Icc s T)) (ht : t ∈ Icc s T) :
    HasDerivWithinAt (fun u => ∫ x in s..u, b x) (b t) (Icc s T) t := by
  let c (x : ℝ) := max s (min x T)
  have cc : Continuous c := by unfold c; fun_prop
  have cs : Continuous (b ∘ c) := cont.comp_continuous cc
    (fun x => ⟨le_max_left _ _,max_le (ht.1.trans ht.2) (min_le_right _ _)⟩)
  have same : ∀ x ∈ Icc s T, (b ∘ c) x = b x := by
    intro x hx
    simp [c,min_eq_left hx.2,max_eq_right hx.1]
  have d := intervalIntegral.integral_hasDerivAt_right (cs.intervalIntegrable s t)
    (cs.stronglyMeasurableAtFilter _ _) cs.continuousAt
  rw [same t ht] at d
  apply d.hasDerivWithinAt.congr_of_mem _ ht
  intro x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  exact fun y hy => (same y ⟨hy.1,hy.2.trans hx.2⟩).symm

variable {v : ℝ → State} {T : ℝ}

/-- The vertical speed at the horizontal location of the tracer. -/
def rise (v : ℝ → State) (r t : ℝ) :=
  (velocity (v t).val 2 ![horizontal r t, r, 0]).re

theorem rise_cont {b g : ℝ → ℝ} (hv : Transverse b g (1/2) T 4 v) (r : ℝ) :
    ContinuousOn (rise v r) (Icc (1/2) T) := by
  have path : Continuous (fun t => ![horizontal r t, r, (0:ℝ)]) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [horizontal] <;> fun_prop
  exact Complex.continuous_re.comp_continuousOn (sample_cont hv.path path 2)

/-- Spatial continuity along the thread at a fixed clock. -/
theorem rise_label_cont (v : ℝ → State) (t : ℝ) : Continuous (fun r => rise v r t) := by
  apply Complex.continuous_re.comp
  refine continuous_tsum ?_ (sum_component (v t) 2) ?_
  · intro k
    simp only [character, angle, horizontal, Fin.sum_univ_three]
    fun_prop
  · intro k r
    simp [unit]

/-- The integrated rise depends continuously on the label at any attained clock. -/
theorem rise_integral_cont {v : ℝ → State} {b g : ℝ → ℝ} {T t : ℝ}
    (hv : Transverse b g (1/2) T 4 v) (ht : t ∈ Icc (1/2:ℝ) T) :
    Continuous (fun r => ∫ u in (1/2:ℝ)..t, rise v r u) := by
  have sub : uIcc (1/2:ℝ) t ⊆ Icc (1/2:ℝ) T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  apply intervalIntegral.continuous_of_dominated_interval (F := rise v)
    (bound := fun u => 8 * ‖hilbert3 (v u)‖)
  · intro r
    exact ((rise_cont hv r).mono sub).aestronglyMeasurable measurableSet_uIcc
      |>.mono_measure (MeasureTheory.Measure.restrict_mono uIoc_subset_uIcc le_rfl)
  · intro r
    apply Eventually.of_forall
    intro u _
    unfold rise
    apply (Complex.abs_re_le_norm _).trans
    rw [← TorusTime.evaluates]
    exact (TorusTime.evaluation _ _).le_of_opNorm_le (TorusTime.evaluation_bound _ _) _
  · exact (continuousOn_const.mul (hv.path.regular.norm.mono sub)).intervalIntegrable
  · exact Eventually.of_forall fun u _ => rise_label_cont v u

/-- Start the tracer at any lifted height at the push. -/
def tracer (v : ℝ → State) (z r t : ℝ) : Point :=
  ![horizontal r t, r, z + ∫ u in (1/2:ℝ)..t, rise v r u]

theorem blue_at_push (v : ℝ → State) (r : ℝ) :
    blue v r (1/2) = original r (1/2) := by
  simp [blue,original,horizontal]

theorem blue_rise (hv : Transverse a (a'+a) (1/2) T 4 v)
    (r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) :
    HasDerivWithinAt (fun u => blue v r u 2) (rise v r t) (Icc (1/2:ℝ) T) t :=
  (height_deriv (rise_cont hv r) ht).const_add (P (1/2) * cos r)

/-- The integrated trajectory follows the full velocity for every push height.
The derivatives at the two ends are taken within the replay interval. -/
theorem tracer_follows {b g : ℝ → ℝ} (hv : Transverse b g (1/2) T 4 v)
    (z r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) (j : Fin 3) :
    HasDerivWithinAt (fun u => tracer v z r u j) (velocity (v t).val j (tracer v z r t)).re
      (Icc (1/2:ℝ) T) t := by
  have vertical := vertical_replay hv.path hv.jump t ht
  have eq (i : Fin 3) (h : ∀ k, ((v t).val - (carrier 4 (1/2) t).val) k i = 0) :
      velocity (v t).val i (tracer v z r t) = velocity (carrier 4 (1/2) t).val i (tracer v z r t) := by
    apply tsum_congr
    intro k
    have e := h k
    rw [Pi.sub_apply,PiLp.sub_apply, sub_eq_zero] at e
    exact congrArg (_ * ·) e
  fin_cases j <;> simp only [Fin.reduceFinMk]
  · rw [eq 0 vertical.first]
    simp [-one_div,tracer,carrier,kick,read_cosine,angle,vector,hMode,Fin.sum_univ_three]
    exact (horizontal_deriv r t).hasDerivWithinAt
  · rw [eq 1 vertical.second]
    simp [-one_div,tracer,carrier,kick,read_cosine,angle,vector,hMode,Fin.sum_univ_three]
    exact (hasDerivAt_const t r).hasDerivWithinAt
  · have e : velocity (v t).val 2 (tracer v z r t) = velocity (v t).val 2 ![horizontal r t,r,0] :=
      height_independent vertical _ _ (tracer v z r t 2)
    rw [e]
    exact (height_deriv (rise_cont hv r) ht).const_add z

/-- The blue film starts at the height reached by the original drive. -/
theorem blue_follows (hv : Transverse a (a'+a) (1/2) T 4 v)
    (r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) (j : Fin 3) :
    HasDerivWithinAt (fun u => blue v r u j) (velocity (v t).val j (blue v r t)).re
      (Icc (1/2:ℝ) T) t :=
  tracer_follows hv (P (1/2) * cos r) r t ht j

theorem same_overhead (v : ℝ → State) (r t : ℝ) :
    blue v r t 0 = gold r t 0 ∧ blue v r t 1 = gold r t 1 := ⟨rfl,rfl⟩


/-- Continuing this prescribed drive past 1 gives the actual unforced
flow at every later time, with time counted afresh there. -/
theorem blue_coasts (hv : Transverse a (a'+a) (1/2) T 4 v) (t : ℝ) (ht : t ∈ Icc 1 T) :
    t - 1 ∈ (flowPrefix (v 1)).attained ∧ PeriodicIVP.flow.value (v 1) (t - 1) = v t := by
  have unforced : Arc v (fun _ => 0) 1 t := by
    apply (hv.path.restrict (by norm_num : (1/2:ℝ) ≤ 1) ht.2).changeForce
    intro x hx
    exact (rest (after hx.1).2.2).1
  have h := unforced.shift
  have arc : ForcedOn (fun x => v (1+x)) (fun _ _ => 0) (fun _ => 0) (t - 1) :=
    ⟨h.regular,continuousOn_const,fun _ _ => le_rfl,h.equation,fun _ _ _ => by simp [negativeRow]⟩
  have e := arc.identify (sub_nonneg.mpr ht.1)
  simpa using And.intro e.1 e.2.1

theorem rise_at_tracer {b g : ℝ → ℝ} (hv : Transverse b g (1/2) T 4 v)
    (z r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) :
    rise v r t = (velocity (v t).val 2 (tracer v z r t)).re :=
  congrArg Complex.re (height_independent (vertical_replay hv.path hv.jump t ht)
    (horizontal r t) r (tracer v z r t 2)).symm

theorem rise_eq {b g : ℝ → ℝ} (hv : Transverse b g (1/2) T 4 v)
    (r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) :
    rise v r t = (velocity (v t).val 2 (blue v r t)).re :=
  rise_at_tracer hv (P (1/2) * cos r) r t ht

/-- A pair of strict velocity signs at switch-off persists on a
nondegenerate interval of the actual coast. -/
theorem persists (hv : Transverse a (a'+a) (1/2) T 4 v) (ht : 1 < T)
    (r : ℝ) (up : 0 < (velocity (v 1).val 2 (blue v r 1)).re)
    (down : (velocity (v 1).val 2 (blue v (π-r) 1)).re < 0) :
    ∃ b ∈ Ioo 1 T, ∀ t ∈ Icc 1 b, 0 < deriv (fun u => blue v r u 2) t ∧
      deriv (fun u => blue v (π-r) u 2) t < 0 := by
  have left : (1/2:ℝ) < 1 := by norm_num
  have near : Icc (1/2) T ∈ 𝓝 (1:ℝ) := Icc_mem_nhds left ht
  have val (q : ℝ) := (rise_cont hv q).continuousAt near
  rw [← rise_eq hv _ _ ⟨left.le,ht.le⟩] at up down
  have good : ∀ᶠ t in 𝓝 (1:ℝ), 0 < rise v r t ∧ rise v (π-r) t < 0 ∧ t < T :=
    ((val r).tendsto.eventually_const_lt up).and
      (((val (π-r)).tendsto.eventually_lt_const down).and (gt_mem_nhds ht))
  obtain ⟨l,u,hl,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp good
  obtain ⟨b,hb,bu⟩ := exists_between hl.2
  refine ⟨b,⟨hb,(sub ⟨hl.1.trans hb,bu⟩).2.2⟩,?_⟩
  intro t hm
  have pos := sub (show t ∈ Ioo l u from ⟨hl.1.trans_le hm.1,hm.2.trans_lt bu⟩)
  have mid : t ∈ Ioo (1/2) T := ⟨left.trans_le hm.1,pos.2.2⟩
  have d (q : ℝ) :=
    ((blue_rise hv q t (Ioo_subset_Icc_self mid)).hasDerivAt (Icc_mem_nhds mid.1 mid.2)).deriv
  rw [d,d]
  exact ⟨pos.1,pos.2.1⟩

end
end APulso.Thread
