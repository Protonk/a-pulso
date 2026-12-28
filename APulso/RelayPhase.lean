import APulso.RelayAxes
import APulso.RelaySignal
import APulso.RelayTranslation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Separate the chosen phase from the two readings computed by one
real horizontal seed. The identity holds at every nonnegative time. -/

namespace APulso.Crosswind.Relay
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section
variable (α b : ℂ)

variable (x r s : ℝ) {t : ℝ}

def gap (x t : ℝ) : ℝ := marked (launch 1 x) t - marked (launch I x) t

theorem phase_identity (z : ℂ) (ht : 0 ≤ t)
    (move : ∀ a : ℂ, marked (launch a (z^2*x)) t = marked (launch (star z*a) x) t) :
    difference (z^2*x) r s t = (r-s) * (z^2).im * gap x t := by
  rw [difference,move,move,move,move]
  rw [axes _ x ht,axes (star z*(1+s*I)) x ht,axes (star z*(r*I)) x ht,axes (star z*(s*I)) x ht]
  simp [gap,pow_two,Complex.mul_re,Complex.mul_im]
  ring

private theorem angle (b : ℂ) :
    phase (b.arg/2)^2 * ‖b‖ = b := by
  have e : phase (b.arg/2)^2 = Complex.exp (b.arg*I) := by
    rw [phase,pow_two,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e,mul_comm,Complex.norm_mul_exp_arg_mul_I]

theorem rotate (h : ℝ) (ht : 0 ≤ t) :
    marked (launch α (phase h^2*x)) t = marked (launch (star (phase h)*α) x) t := by
  have u : phase h * star (phase h) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [phase,Complex.norm_exp]
  simpa only [← mul_assoc,u,one_mul] using translated (star (phase h)*α) x h ht

theorem phase_law (ht : 0 ≤ t) :
    difference b r s t * ‖b‖ = (r-s) * b.im * gap ‖b‖ t := by
  have h := phase_identity ‖b‖ r s (phase (b.arg/2)) ht
    (fun a => rotate a ‖b‖ (b.arg/2) ht)
  rw [angle] at h
  have im := congrArg Complex.im (angle b)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] at im
  rw [h,← im]
  ring

theorem private_at (hrs : r ≠ s) (ht : 0 ≤ t) :
    difference b r s t = 0 ↔ b.im = 0 ∨ gap ‖b‖ t = 0 := by
  by_cases h : b = 0
  · simp [h,hidden 0 r s (by simp) ht]
  have e := phase_law b r s ht
  rw [← mul_eq_zero_iff_right (norm_ne_zero_iff.mpr h),e]
  simp [sub_ne_zero.mpr hrs]

/-- When the two real-seed readings agree, every phase at this
amplitude gives the same response on each circle of vertical inputs. -/
theorem radial (ht : 0 ≤ t) (meet : gap ‖b‖ t = 0) :
    marked (launch α b) t = ‖α‖^2 * marked (launch 1 ‖b‖) t := by
  have eq := rotate α ‖b‖ (b.arg/2) ht
  have n : ‖star (phase (b.arg/2)) * α‖ = ‖α‖ := by
    simp [phase,Complex.norm_exp]
  rw [angle,axes _ _ ht,← (sub_eq_zero.mp meet),← add_mul] at eq
  rw [eq,← n,Complex.sq_norm,Complex.normSq_apply,sq,sq]

/-- At a meeting the comparison sees only the component of the
increment along the separation of the two vertical labels. -/
theorem kick_at_meeting (u v d : ℂ) (ht : 0 ≤ t) (meet : gap ‖b‖ t = 0) :
    (marked (launch (u+d) b) t - marked (launch (v+d) b) t) -
      (marked (launch u b) t - marked (launch v b) t) =
      2 * marked (launch 1 ‖b‖) t * (star d * (u-v)).re := by
  rw [radial _ b ht meet,radial (v+d) b ht meet,radial u b ht meet,radial v b ht meet]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

/-- The same phase factor multiplies a different observation in the
real-seed motion, the imaginary part of the new horizontal row. -/
def wave (b : ℂ) (t : ℝ) := (PeriodicIVP.flow.value (launch 0 b) t).val mode.k 1

theorem wave_rotate (h : ℝ) (ht : 0 ≤ t) :
    wave (phase h^2 * x) t = phase h^2 * wave x t := by
  have eq := coast_translate h (launch_translate 0 x h) ((family x).live 0 ht)
  rw [mul_zero] at eq
  have c : H5Translation.character 0 h mode.k = phase h^2 := by
    simp [H5Translation.character,H5Translation.coordinate,mode,vector,phase,pow_two,
      ← Complex.exp_add]
    congr 1
    ring
  simp only [wave,eq,H5Translation.translateCoeffs,c,PiLp.smul_apply,smul_eq_mul]

theorem signal_law (ht : 0 ≤ t) :
    signal α b t * ‖b‖ = -b.im * (wave ‖b‖ t).im := by
  have e : signal α b t = (wave b t).re :=
    congrArg Complex.re (sub_eq_zero.mp (((family b).vertical α ht).second mode.k))
  have v := wave_rotate ‖b‖ (b.arg/2) ht
  rw [angle] at v
  have im := congrArg Complex.im (angle b)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] at im
  have real : (wave ‖b‖ t).re = 0 := silent_signal 0 ‖b‖ (by simp) ht
  rw [e,v,Complex.mul_re,real,← im]
  ring

theorem joint_law (ht : 0 ≤ t) :
    difference b r s t * (wave ‖b‖ t).im =
      -(r-s) * signal α b t * gap ‖b‖ t := by
  by_cases h : b = 0
  · subst b
    rw [hidden 0 r s (by simp) ht,silent_signal α 0 (by simp) ht]
    ring
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr h)
  linear_combination (wave ‖b‖ t).im * phase_law b r s ht +
    (r-s) * gap ‖b‖ t * signal_law α b ht

end
end APulso.Crosswind.Relay
