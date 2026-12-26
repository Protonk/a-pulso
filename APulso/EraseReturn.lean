import APulso.ErasePair

/-! Equal velocities throughout the entire coast, prescribed material
separation. The release time and both drives are fixed before the
coast is observed. -/

namespace APulso.Erase
open Real Set Filter Nine Toromi Toromi.Sobolev Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Lifetime
open Thread (Follows read_cosine read_sum)
noncomputable section

variable {a g : ℝ → ℝ} {F : Rows}

/-- Combine the unique attained replays into a single path. -/
theorem System.replay (h : System a g F) :
    ∃ v, ∀ T, 0 ≤ T → Transverse a g 0 T 4 v := by
  have der : ∀ t, HasDerivAt a ((g-a) t) t := h.profile
  have ca := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  have ex (T : ℝ) : ∃ v, Transverse a g 0 (max 0 T) 4 v := by
    obtain ⟨v,hv,_⟩ := transverse_all a (g-a) der (h.force.sub ca) (le_max_left 0 T) 4
    exact ⟨v,by simpa using hv⟩
  choose q ok using ex
  let v (t : ℝ) := q t t
  refine ⟨v,fun T hT => ?_⟩
  have same (t : ℝ) (ht : t ∈ Icc 0 T) : v t = q T t :=
    ((ok t).path.restrict le_rfl (le_max_right 0 t)).unique
      ((ok T).path.restrict le_rfl (ht.2.trans (le_max_right _ _)))
      ((ok t).jump.trans (ok T).jump.symm) (right_mem_Icc.mpr ht.1)
  have run := (ok T).path.restrict le_rfl (le_max_right 0 T)
  refine ⟨⟨run.regular.congr (fun x hx => congrArg hilbert3 (same x hx)),?_⟩,(ok 0).jump⟩
  intro t ht k
  rw [same t ⟨ht.1,ht.2.le⟩]
  apply (run.equation t ht k).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with y hy hz
  rw [same y ⟨ht.1.trans hy,le_of_lt hz⟩]

def gold (a : ℝ → ℝ) (t : ℝ) := addKick (uy a t) (carrier 4 0 t)
def mark (a : ℝ → ℝ) (t : ℝ) : Point := ![X t,0,displacement a t]
def diagonal (a : ℝ → ℝ) (r t : ℝ) : Point := ![r,r,displacement a t * cos r]

theorem displacement_der (ca : Continuous a) (t : ℝ) :
    HasDerivAt (displacement a) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ca.intervalIntegrable _ _)
    (ca.stronglyMeasurableAtFilter _ _) ca.continuousAt

theorem unedited (ca : Continuous a) (r t : ℝ) :
    Follows (ux a) (diagonal a r) t ∧ Follows (uy a) (diagonal a r) t := by
  constructor <;> intro j <;> fin_cases j <;>
    simp [ux,uy,diagonal,read_cosine,angle,vector,xMode,yMode,Fin.sum_univ_three] <;>
    first | exact (displacement_der ca t).mul_const (cos r) | exact hasDerivAt_const t r

theorem gold_follows (ca : Continuous a) (t : ℝ) : Follows (gold a) (mark a) t := by
  have dx : HasDerivAt X (speed 4 0 t) t := by
    apply (((dp t).const_sub 1).const_mul 4).congr_deriv
    simp [speed,p]
  intro j
  fin_cases j <;>
    simp [gold,read_sum,uy,carrier,kick,mark,read_cosine,angle,vector,yMode,hMode,
      Fin.sum_univ_three] <;>
    first | exact dx | exact displacement_der ca t | exact hasDerivAt_const t 0

theorem gold_end {t : ℝ} (ht : a t = 0) : gold a t = carrier 4 0 t := by
  apply Subtype.ext
  change (uy a t).val + _ = _
  rw [(rest ht).2,zero_add]

theorem shear_reading (t : ℝ) : observable (carrier 4 0 t) = exp (-8 * p t ^ 2) := by
  rw [carrier,kick_G,speed,p,sub_zero]
  ring_nf


/-- The observations on the two fluids. Heights are measured on the
cover. A separation of one is visible even modulo the period. -/
structure Separation (H L : ℝ) (a g : ℝ → ℝ) (v : ℝ → State)
    (blue : ℝ → Point) (B G : ℝ) : Prop where
  release : 1 < H
  start : a 0 = 0 ∧ g 0 = 0
  signed : a 1 < 0 ∧ ∃ t ∈ Ioo 0 H, 0 < a t
  profile : ∀ t, HasDerivAt a (g t - a t) t
  force : Continuous g
  originals : ∀ T, Arc (ux a) (fun t => (ux g t).val) 0 T ∧
    Arc (uy a) (fun t => (uy g t).val) 0 T
  common : ∀ r t, Follows (ux a) (diagonal a r) t ∧ Follows (uy a) (diagonal a r) t
  replay : ∀ T, 0 ≤ T → Transverse a g 0 T 4 v ∧ Arc (gold a) (fun t => (uy g t).val) 0 T
  origin : blue 0 = ![0,0,0] ∧ mark a 0 = ![0,0,0]
  motion : ∀ t, 0 ≤ t → Follows v blue t ∧ Follows (gold a) (mark a) t
  signs : B < 0 ∧ 0 < G ∧ G - B = L
  coast : ∀ t, H ≤ t → a t = 0 ∧ g t = 0 ∧
    v t = carrier 4 0 t ∧ gold a t = carrier 4 0 t ∧
    blue t = ![X t,0,B] ∧ mark a t = ![X t,0,G]

theorem Separation.fresh {H L B G : ℝ} {v : ℝ → State} {blue : ℝ → Point}
    (h : Separation H L a g v blue B G) {t : ℝ} (ht : H ≤ t) :
    observable (v t) = exp (-8 * p t ^ 2) ∧ observable (gold a t) = exp (-8 * p t ^ 2) := by
  obtain ⟨_,_,e,f,_⟩ := h.coast t ht
  rw [e,f,shear_reading]
  exact ⟨rfl,rfl⟩

/-- One delay and one common vertical multiplier suffice. The same
velocity and material paths work at all clocks, including the coast. -/
theorem two_pulses :
    ∀ᶠ d in atTop, ∀ L : ℝ, 0 < L → ∃ r > 0, ∃ v, Separation (d+1) L (pair d r wave) (pair d r drive)
      v (position (field d r)) (r * contrast d lift) (r * contrast d impulse) := by
  filter_upwards [prescribe] with d h
  intro L hL
  have hd := h.1
  obtain ⟨r,hr,down,up,diff⟩ := h.2 L hL
  have pos : 0 ≤ d := by linarith
  let a := pair d r wave
  let g := pair d r drive
  have h := pair_system pos r
  have der : ∀ t, HasDerivAt a ((g-a) t) t := h.profile
  have ca := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  obtain ⟨v,hv⟩ := h.replay
  have z : g 0 = 0 := by
    simp [g,pair,mix,drive_off pos (show (0:ℝ) ∉ Ioo d (d+1) from fun u => u.1.not_ge pos),
      drive_off (le_refl (0:ℝ)) (show (0:ℝ) ∉ Ioo 0 (0+1) by simp)]
  refine ⟨r,hr,v,by linarith,⟨h.start,z⟩,changes_sign hd hr up,h.profile,h.force,?_,
    unedited ca,?_,⟨at_origin _,by simp [mark,displacement,X,p]⟩,?_,⟨down,up,diff⟩,?_⟩
  · intro T
    simpa [a,g] using And.intro (x_arc a (g-a) der 0 T) (y_arc a (g-a) der 0 T)
  · intro T hT
    refine ⟨hv T hT,?_⟩
    unfold gold
    simpa [a,g] using parallel a (g-a) der 4 0 T (carrier_arc 4 0 T)
  · intro t ht
    exact ⟨h.follows (hv t ht) (right_mem_Icc.mpr ht),gold_follows ca t⟩
  intro t ht
  have p : 0 ≤ t := by linarith
  obtain ⟨endA,endG,silent⟩ := closed pos r ht
  obtain ⟨b,k⟩ := heights pos r ht
  exact ⟨endA,endG,h.terminal (hv t p) (right_mem_Icc.mpr p) silent,gold_end endA,
    by simp only [position,b],by simp only [mark,k]⟩

/-- The separation can in particular be smaller than a period. -/
theorem unit_gap : ∃ H a g v blue B G, Separation H 1 a g v blue B G := by
  obtain ⟨d,h⟩ := two_pulses.exists
  obtain ⟨r,_,v,h⟩ := h 1 (by norm_num)
  exact ⟨_,_,_,_,_,_,_,h⟩

end
end APulso.Erase
