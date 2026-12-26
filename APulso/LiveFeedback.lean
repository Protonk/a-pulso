import APulso.LiveRegular
import APulso.VerticalReading

/-! A controller left running during a transverse replay. It reads the
vertical amplitude as before and cancels the current nonlinear term.
On the unperturbed shear this is exactly the original command. -/

namespace APulso.Feedback
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Nine Set
noncomputable section

def liveForce (u : State) : Coeffs := (force u).val - bilinear u.val u.val

def Live (u : ℝ → State) (s t : ℝ) := Arc u (fun x => liveForce (u x)) s t

def replay (a : ℝ → ℝ) (ε s x : ℝ) := addKick (ux a x) (carrier ε s x)

theorem liveForce_ux (a : ℝ → ℝ) (x : ℝ) :
    liveForce (ux a x) = (force (ux a x)).val := by
  rw [liveForce,ux,Wave.cosine_bilinear,sub_zero]

theorem replay_start (a : ℝ → ℝ) (ε s : ℝ) :
    replay a ε s s = addKick (ux a s) (kick ε) := by rw [replay,carrier_start]

theorem replay_zero (a : ℝ → ℝ) (s x : ℝ) : replay a 0 s x = ux a x := by
  apply Subtype.ext
  change (ux a x).val + (carrier 0 s x).val = (ux a x).val
  rw [carrier,speed,zero_mul,kick,Wave.cosine_scaled _ 0,zero_smul,add_zero]

theorem amplitude_replay (a : ℝ → ℝ) (ε s x : ℝ) : amplitude (replay a ε s x) = a x := by
  rw [← amplitude_ux a x]
  change 2 * (((ux a x).val (key 0) + (carrier ε s x).val (key 0)) 2).re = _
  simp only [carrier,PiLp.add_apply,kick_flat,add_zero]
  rfl

/-- No signal reaches the original observation row at any time. -/
theorem test_replay (a : ℝ → ℝ) (ε s x : ℝ) : test (replay a ε s x) = 0 := by
  have eq (m : ℤ) : row (replay a ε s x) m = row (ux a x) m := by
    simp only [row,replay,addKick,Pi.add_apply,PiLp.add_apply,carrier,kick_flat,add_zero]
  simp [test,eq,x_row]

theorem live_field (v : State) (k : Lattice) :
    vectorField 1 v.val k + liveForce v k = (-(length k)^2) • v.val k + (force v).val k := by
  rw [vectorField,one_smul,PeriodicStability.laplacian,liveForce,Pi.sub_apply]
  abel

variable {u v : ℝ → State} {a : ℝ → ℝ} {s t x : ℝ}

theorem Live.heat (hu : Live u s t) (hx : x ∈ Ico s t) (k : Lattice) :
    HasDerivWithinAt (fun y => (u y).val k)
      ((-(length k)^2) • (u x).val k + (force (u x)).val k) (Ici x) x := by
  rw [← live_field]
  exact Arc.equation hu x hx k

/-- Adding the horizontal heat response supplies the entire replay. -/
theorem live_replay (hu : Evolves (ux a) s t) (ε : ℝ) : Live (replay a ε s) s t := by
  have base : Live (ux a) s t := by simp only [Live,liveForce_ux]; exact hu
  have hc := carrier_arc ε s t
  constructor
  · apply ((Arc.regular hu).add hc.regular).congr
    intro x _
    apply lp.ext
    funext k
    exact smul_add (length k ^ 3) ((ux a x).val k) ((carrier ε s x).val k)
  · intro x hx k
    apply ((base.heat hx k).add (hc.equation x hx k)).congr_deriv
    have command : force (replay a ε s x) = force (ux a x) := by
      rw [force,force,amplitude_replay,amplitude_ux]
    rw [live_field,command,vectorField,one_smul,PeriodicStability.laplacian,
      show bilinear (carrier ε s x).val (carrier ε s x).val = 0 from
        Wave.cosine_bilinear _ _,Pi.zero_apply,add_zero,add_zero]
    change _ = (-(length k)^2) • ((ux a x).val k + (carrier ε s x).val k) + _
    rw [smul_add]
    abel

/-- The measured amplitude evolves autonomously from any regular input state. -/
theorem Live.amplitude_law (hu : Live u s t) (hx : x ∈ Ico s t) :
    HasDerivWithinAt (fun y => amplitude (u y)) (drift (amplitude (u x))) (Ici x) x := by
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x
    (read.hasFDerivAt.comp_hasDerivWithinAt x (hu.heat hx (key 0)))
  apply (d.const_mul 2).congr_deriv
  have h : amplitude (force (u x)) = controller (amplitude (u x)) :=
    amplitude_ux (fun _ => controller (amplitude (u x))) 0
  rw [show length (key 0) = 1 from xLength,one_pow,neg_smul,one_smul]
  change 2 * (((-(u x).val (key 0)) + (force (u x)).val (key 0)) 2).re = _
  rw [PiLp.add_apply,PiLp.neg_apply,Complex.add_re,Complex.neg_re,mul_add,mul_neg]
  change -amplitude (u x) + amplitude (force (u x)) = _
  rw [h,controller,neg_add_cancel_left]

theorem Live.same_amplitude (hu : Live u s t) (hv : Live v s t)
    (start : amplitude (u s) = amplitude (v s)) :
    EqOn (fun y => amplitude (u y)) (fun y => amplitude (v y)) (Icc s t) := by
  have ant : Antitone drift := fun _ _ h => mul_le_mul_of_nonneg_left
    (sub_le_sub (Real.sqrt_le_sqrt (neg_le_neg h)) (Real.sqrt_le_sqrt h)) (by norm_num)
  have cont {w : ℝ → State} (hw : Live w s t) :
      ContinuousOn (fun y => amplitude (w y)) (Icc s t) :=
    (Complex.continuous_re.comp_continuousOn (row_cont hw 0)).const_mul _
  intro x hx
  have dec := integrate_upper
    (f := fun y => (amplitude (u y) - amplitude (v y))^2) (g := fun _ => 0) hx.1
    ((((cont hu).sub (cont hv)).pow 2).mono (Icc_subset_Icc le_rfl hx.2)) continuousOn_const (by
      intro y hy
      have h : y ∈ Ico s t := ⟨hy.1,hy.2.trans_le hx.2⟩
      refine ⟨_,((hu.amplitude_law h).sub (hv.amplitude_law h)).fun_pow 2,?_⟩
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      rcases le_total (amplitude (u y)) (amplitude (v y)) with h|h
      · exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h))
          (sub_nonneg.mpr (ant h))
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (sub_nonpos.mpr (ant h)))
  have zero : (amplitude (u x) - amplitude (v x))^2 ≤ 0 := by simpa [start] using dec
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm zero (sq_nonneg _)))

/-- Agreement of the scalar commands leaves a homogeneous heat
equation in every row of the difference. -/
theorem Live.unique (hu : Live u s t) (hv : Live v s t) (init : u s = v s) :
    EqOn u v (Icc s t) := by
  have same := hu.same_amplitude hv (congrArg amplitude init)
  intro x hx
  apply Subtype.ext
  funext k
  have cont {w : ℝ → State} (hw : Live w s t) :
      ContinuousOn (fun y => (w y).val k) (Icc s x) := by
    let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
    apply (read.continuous.comp_continuousOn
      ((Arc.regular hw).mono (Icc_subset_Icc le_rfl hx.2))).congr
    exact fun y _ => (PeriodicL2.unweight_modes (w y).property.1.1 (fun _ => rfl) _).symm
  let : InnerProductSpace ℝ CVec := InnerProductSpace.rclikeToReal ℂ CVec
  have dec := integrate_upper (f := fun y => ‖(u y).val k - (v y).val k‖^2)
    (g := fun _ => 0) hx.1 (((cont hu).sub (cont hv)).norm.pow 2) continuousOn_const (by
      intro y hy
      have h : y ∈ Ico s t := ⟨hy.1,hy.2.trans_le hx.2⟩
      have eq : force (u y) = force (v y) := by
        have heq : amplitude (u y) = amplitude (v y) := same ⟨h.1,h.2.le⟩
        rw [force,force,heq]
      refine ⟨_,((hu.heat h k).sub (hv.heat h k)).norm_sq,?_⟩
      rw [eq,add_sub_add_right_eq_sub,← smul_sub,real_inner_smul_right,Pi.sub_apply,
        real_inner_self_eq_norm_sq]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)))
  have zero : ‖(u x).val k - (v x).val k‖^2 ≤ 0 := by simpa [init] using dec
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm zero (sq_nonneg _))))

/-- The signal remaining at a clock after merger is just the common
horizontal heat response, at any amplitude. -/
theorem replay_only_carrier (a : ℝ → ℝ) (ε s x : ℝ) (zero : a x = 0) :
    replay a ε s x = carrier ε s x := by
  apply Subtype.ext
  change (ux a x).val + (carrier ε s x).val = (carrier ε s x).val
  rw [ux,zero,Wave.cosine_scaled _ 0,zero_smul,zero_add]

/-- The original shear branches and their entire transverse families
merge at exactly the same instant. The law is fixed across all trials. -/
theorem live_collision {T H : ℝ} (hs : 0 ≤ s) (st : s < T) (th : T ≤ H) (ε : ℝ) :
    Live (replay (branch T) ε s) s H ∧ Live (replay (-branch T) ε s) s H ∧
    replay (branch T) ε s s ≠ replay (-branch T) ε s s ∧
    replay (branch T) ε s H = carrier ε s H ∧ replay (-branch T) ε s H = carrier ε s H ∧
    ∀ x, replay (branch T) ε s x = replay (-branch T) ε s x ↔ T ≤ x := by
  obtain ⟨hu,hv,_,_,meet⟩ := collision T H (hs.trans_lt st) th
  have iff (x : ℝ) : replay (branch T) ε s x = replay (-branch T) ε s x ↔ T ≤ x := by
    rw [← meet x]
    constructor
    · intro eq
      exact Subtype.ext (add_right_cancel (congrArg Subtype.val eq))
    · intro eq
      rw [replay,replay,eq]
  exact ⟨live_replay (Arc.restrict hu hs le_rfl) ε,live_replay (Arc.restrict hv hs le_rfl) ε,
    fun eq => st.not_ge ((iff s).mp eq),
    replay_only_carrier _ _ _ _ (by simp [branch,max_eq_left (sub_nonpos.mpr th)]),
    replay_only_carrier _ _ _ _ (by simp [branch,max_eq_left (sub_nonpos.mpr th)]),iff⟩

private theorem replay_energy (a : ℝ → ℝ) (ε s x : ℝ) (k : Lattice) :
    ‖(replay a ε s x).val k‖^2 = ‖(carrier ε s x).val k‖^2 + ‖(ux a x).val k‖^2 := by
  have diff : (replay a ε s x).val - (carrier ε s x).val = (ux a x).val :=
    add_sub_cancel_right _ _
  have vert : Vertical ((replay a ε s x).val - (carrier ε s x).val) := by
    rw [diff]
    exact x_vertical _ _
  rw [vertical_norm_sq (b := carrier ε s x) (kick_flat _) vert,← Pi.sub_apply,diff]

/-- The accumulated action agrees even on the kicked runs. -/
theorem replay_weight (a : ℝ → ℝ) (ε s x : ℝ) :
    arcWeight (replay a ε s) s x = arcWeight (replay (-a) ε s) s x := by
  have row_eq (y : ℝ) (k : Lattice) :
      ‖(replay a ε s y).val k‖ = ‖(replay (-a) ε s y).val k‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have neg : (ux (-a) y).val = -(ux a y).val := by
      rw [ux,ux,Pi.neg_apply,Wave.cosine_scaled _ (-(a y)),Wave.cosine_scaled _ (a y),neg_smul]
    rw [replay_energy,replay_energy,neg,Pi.neg_apply,norm_neg]
  simp only [arcWeight,wiener,row_eq]

/-- The drive produced in an individual replay is admissible in the
prescribed-force interface, with its attained discount and state. -/
theorem realized {ε H : ℝ} (ca : Continuous a) (hu : Live (replay a ε s) s H) (sh : s ≤ H) :
    ∃ g : ℝ → State, Continuous (fun x => hilbert5 (g x)) ∧
      (∀ x, (g x).val = liveForce (replay a ε s x)) ∧
      forcedEndpoint g s H (addKick (ux a s) (kick ε)) =
        some (arcWeight (replay a ε s) s H, replay a ε s H) := by
  obtain ⟨g,cg,cmd⟩ := live_regular ca ε s
  have law : ∀ x, (g x).val = liveForce (replay a ε s x) := cmd
  refine ⟨g,cg,law,?_⟩
  have path : Arc (replay a ε s) (fun x => (g x).val) s H := by
    simp only [law]
    exact hu
  exact path.endpoint sh (replay_start a ε s)

/-- Every signed transverse amplitude gives the same attained
discount and terminal state on both branches. The drives are the
commands actually issued by the same controller in the two trials. -/
theorem live_endpoints {T H : ℝ} (hs : 0 ≤ s) (st : s < T) (th : T ≤ H) (ε : ℝ) :
    ∃ (g h : ℝ → State) (q : ℝ), 0 < q ∧
      Continuous (fun x => hilbert5 (g x)) ∧ Continuous (fun x => hilbert5 (h x)) ∧
      (∀ x, (g x).val = liveForce (replay (branch T) ε s x)) ∧
      (∀ x, (h x).val = liveForce (replay (-branch T) ε s x)) ∧
      forcedEndpoint g s H (addKick (ux (branch T) s) (kick ε)) = some (q, carrier ε s H) ∧
      forcedEndpoint h s H (addKick (ux (-branch T) s) (kick ε)) = some (q, carrier ε s H) := by
  obtain ⟨hu,hv,_,ut,vt,_⟩ := live_collision hs st th ε
  have ca : Continuous (branch T) := by unfold branch; fun_prop
  obtain ⟨g,cg,gu,eg⟩ := realized ca hu (st.le.trans th)
  obtain ⟨h,ch,hv,eh⟩ := realized ca.neg hv (st.le.trans th)
  rw [ut] at eg
  rw [vt,← replay_weight] at eh
  exact ⟨g,h,_,arcWeight_pos _ _ _,cg,ch,gu,hv,eg,eh⟩

end
end APulso.Feedback
