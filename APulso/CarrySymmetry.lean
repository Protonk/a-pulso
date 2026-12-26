import APulso.CarryReflection
import APulso.EraseUnique

/-! The live scalar controller is odd in the vertical amplitude. Opposite
vertical inputs at a common transverse kick retain equal scalar readings
even when the signed responses distinguish them. -/

namespace APulso.Feedback
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Nine Vertical Set
noncomputable section

variable {u v : ℝ → State} {a : ℝ → ℝ} {ε s H : ℝ}

theorem mirror_row (u : State) (b : ℝ) (m : ℤ) :
    row (mirror u (kick b)) m = -row u m := by
  change ((kick b).val (key m) - (u.val (key m) - (kick b).val (key m))) 2 = _
  simp [row,kick_flat]

theorem mirror_test (u : State) (b : ℝ) :
    test (mirror u (kick b)) = -test u := by
  simp only [test,mirror_row,Complex.neg_im]
  ring

theorem mirror_amplitude (u : State) (b : ℝ) :
    amplitude (mirror u (kick b)) = -amplitude u := by
  simp [amplitude,mirror_row]

theorem mirror_force (u : State) (b : ℝ) :
    (force (mirror u (kick b))).val = -(force u).val := by
  have odd (r : ℝ) : controller (-r) = -controller r := by
    simp only [controller,drift,neg_neg]
    ring
  rw [force,mirror_amplitude,odd,force,Wave.cosine_scaled _ (-controller _),neg_smul,
    Wave.cosine_scaled _ (controller _)]

/-- The transverse carrier is the entire horizontal motion even when
the controller is reading the kicked field. -/
theorem Evolves.vertical_gap (hu : Evolves u s H)
    (init : Vertical ((u s).val - (kick ε).val)) :
    ∀ t ∈ Icc s H, Vertical ((u t).val - (carrier ε s t).val) := by
  refine Arc.vertical_difference hu (carrier_arc ε s H) (fun _ _ => kick_plane _) ?_ ?_
  · intro t _
    rw [sub_zero]
    exact x_vertical (fun x => controller (amplitude (u x))) t
  simpa only [carrier_start] using init

/-- The opposite vertical input gives the reflected solution at each
attained clock. This statement also applies to large common kicks. -/
theorem Evolves.mirror_eq (hu : Evolves u s H) (hv : Evolves v s H)
    (init : Vertical ((u s).val - (kick ε).val)) (opp : v s = mirror (u s) (kick ε)) :
    EqOn v (fun t => mirror (u t) (carrier ε s t)) (Icc s H) := by
  have arc := Arc.mirror_vertical hu (carrier_arc ε s H) (fun _ _ => kick_plane _)
    (hu.vertical_gap init)
  apply hv.unique
  · simp only [Evolves,carrier,mirror_force]
    exact arc
  simpa only [carrier_start] using opp

/-- The whole accumulated weight profile and fresh reading profile
coincide. This uses a new unforced comparison at every observation. -/
theorem Evolves.mirror_readings (hu : Evolves u s H) (hv : Evolves v s H)
    (init : Vertical ((u s).val - (kick ε).val)) (opp : v s = mirror (u s) (kick ε))
    (t : ℝ) (ht : t ∈ Icc s H) :
    arcWeight u s t = arcWeight v s t ∧ observable (u t) = observable (v t) := by
  have eq := hu.mirror_eq hv init opp
  have gap := hu.vertical_gap init
  constructor
  · unfold arcWeight
    apply congrArg Real.exp
    apply congrArg Neg.neg
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro x hx
    have h : x ∈ Icc s H := ⟨hx.1,hx.2.trans ht.2⟩
    dsimp only
    rw [eq h,mirror_mass (gap x h) (kick_flat _)]
  let w := carrier (speed ε s t) 0
  have start : w 0 = carrier ε s t := carrier_start _ _
  have g : Vertical ((u t).val - (w 0).val) := by rw [start]; exact gap t ht
  have fresh := mirror_observable w (fun r _ => carrier_arc _ _ r)
    (fun _ _ => kick_plane _) (fun _ _ => kick_flat _) g
  rw [start] at fresh
  rw [eq ht]
  exact fresh.symm

/-- Equal scalar profiles at a common transverse kick, including the
case of opposite branches at any time before their unedited merger. -/
theorem carry_symmetry (hu : Evolves u s H) (hv : Evolves v s H)
    (ju : u s = addKick (ux a s) (kick ε)) (jv : v s = addKick (ux (-a) s) (kick ε))
    (t : ℝ) (ht : t ∈ Icc s H) :
    arcWeight u s t = arcWeight v s t ∧ observable (u t) = observable (v t) := by
  apply hu.mirror_readings hv (ε := ε) _ _ t ht
  · rw [ju]
    change Vertical ((ux a s).val + (kick ε).val - (kick ε).val)
    rw [add_sub_cancel_right]
    exact x_vertical a s
  rw [ju,jv]
  apply Subtype.ext
  change (ux (-a) s).val + (kick ε).val =
    (kick ε).val - ((ux a s).val + (kick ε).val - (kick ε).val)
  rw [ux,ux,Pi.neg_apply,Wave.cosine_scaled _ (-(a s)),neg_smul,
    Wave.cosine_scaled _ (a s),add_sub_cancel_right]
  abel

end
end APulso.Feedback
