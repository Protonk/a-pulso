import APulso.DriftSolution
import APulso.CarryRows

/-! A proposed history r of the return from the transported rows
determines a target amplitude a and a command controller(a). Under that
command let b be the heat response without a transverse kick.
The difference a - b solves a unit-rate heat equation driven by r. -/

namespace APulso.Feedback
open Set Toromi Toromi.SuccessorProcedure Toromi.GlobalControl Nine
noncomputable section

structure Trial (c s H : ℝ) (r a b : ℝ → ℝ) : Prop where
  ca : Continuous a
  cb : Continuous b
  init : a s = c
  start : b s = c
  target : ∀ t ∈ Icc s H, HasDerivAt a (drift (a t) + r t) t
  heat : ∀ t ∈ Icc s H, HasDerivAt b (-b t + controller (a t)) t

variable {c s H d : ℝ} {r q a b u v : ℝ → ℝ}

theorem trial_exists (st : s ≤ H) (cr : Continuous r) (c : ℝ) :
    ∃ a b, Trial c s H r a b ∧
      Arc (ux b) (fun x => (ux (controller ∘ a) x).val) s H := by
  obtain ⟨a,ca,start,da⟩ := drift_solution st cr c
  obtain ⟨b,cb,init,base,db⟩ := heat_reference
    (continuous_controller.comp ca).continuousOn st c
  exact ⟨a,b,⟨ca,cb,start,init,da,db⟩,base⟩

theorem Trial.correction (h : Trial c s H r a b) (t : ℝ) (ht : t ∈ Icc s H) :
    HasDerivAt (a-b) (-((a-b) t) + r t) t := by
  apply ((h.target t ht).sub (h.heat t ht)).congr_deriv
  rw [controller,Pi.sub_apply]
  ring

/-- Both the target and its correction have gain at most the interval
length. The controller itself is not Lipschitz at extinction. -/
theorem Trial.compare (h : Trial c s H r a b) (k : Trial c s H q u v)
    (hd : 0 ≤ d) (gap : ∀ t ∈ Icc s H, |r t - q t| ≤ d) (t : ℝ) (ht : t ∈ Icc s H) :
    |b t - v t| ≤ 2 * (H-s) * d := by
  have target := drift_comparison hd k.ca.continuousOn h.ca.continuousOn
    (h.init.trans k.init.symm) (fun x hx =>
      let m : x ∈ Icc s H := ⟨hx.1,hx.2.le⟩
      ⟨_,_,(k.target x m).hasDerivWithinAt,(h.target x m).hasDerivWithinAt,gap x m⟩) ht
  have heat := antitone_comparison (b := fun y => -y) (fun _ _ p => neg_le_neg p)
    hd (k.ca.sub k.cb).continuousOn (h.ca.sub h.cb).continuousOn
    (by simp [h.init,k.init,h.start,k.start]) (fun x hx =>
      let m : x ∈ Icc s H := ⟨hx.1,hx.2.le⟩
      ⟨_,_,(k.correction x m).hasDerivWithinAt,(h.correction x m).hasDerivWithinAt,gap x m⟩) ht
  simp only [Pi.sub_apply,abs_le] at target heat ⊢
  constructor <;> linarith only [target,heat,mul_le_mul_of_nonneg_left ht.2 hd]

theorem Trial.bound (h : Trial c s H r a b)
    (hd : 0 ≤ d) (cap : ∀ t ∈ Icc s H, |r t| ≤ d) (t : ℝ) (ht : t ∈ Icc s H) :
    |b t| ≤ |c| + 2 * (H-s) * d := by
  obtain ⟨w,cw,start,dw⟩ := drift_solution (ht.1.trans ht.2) (continuous_const (y := 0)) c
  have orig : Trial c s H (fun _ => 0) w w := by
    refine ⟨cw,cw,start,start,dw,fun x hx => ?_⟩
    apply (dw x hx).congr_deriv
    rw [controller]; ring
  have diff := h.compare orig hd (by simpa using cap) _ ht
  have zero : drift 0 = 0 := by simp [drift]
  have mono := integrate_upper (f := fun x => (w x)^2) (g := fun _ => 0)
    ht.1 (cw.pow 2).continuousOn continuousOn_const (by
      intro x hx
      refine ⟨_,((dw x ⟨hx.1,hx.2.le.trans ht.2⟩).fun_pow 2).hasDerivWithinAt,?_⟩
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,add_zero]
      rcases le_total (w x) 0 with l|l
      · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (by norm_num) l) (zero.ge.trans (drift_antitone l))
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ((drift_antitone l).trans zero.le))
  have bw : |w t| ≤ |c| := by
    rw [← sq_le_sq]
    simpa [start] using mono
  linarith only [abs_sub_abs_le_abs_sub (b t) (w t),diff,bw]

end
end APulso.Feedback
