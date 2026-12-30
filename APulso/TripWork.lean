import APulso.TripPlayback
import APulso.TripLoad

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Toromi.PeriodicL2 Set Real
noncomputable section

theorem neg_left (x y : Coeffs) : bilinear (-x) y = -bilinear x y := by
  funext k
  simp only [bilinear,advectTerm,projection,Pi.neg_apply,tsum_neg,
    inner_neg_right,neg_div,neg_smul,mul_neg]
  abel

theorem neg_right (x y : Coeffs) : bilinear x (-y) = -bilinear x y := by
  funext k
  simp only [bilinear,advectTerm,projection,Pi.neg_apply,smul_neg,tsum_neg,
    inner_neg_right,neg_div,neg_smul]
  abel

private theorem conv (u v : State) : converges u.val v.val :=
  convolution_converges
    (lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2)
    (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2)

private theorem polarization (v w : State) (zero : bilinear v.val v.val = 0)
    (V W P Q R : Hilbert)
    (vm : ∀ k, V k = weighted 3 v.val k)
    (wm : ∀ k, W k = weighted 3 w.val k)
    (pm : ∀ k, P k = weighted 3 (bilinear v.val w.val) k)
    (qm : ∀ k, Q k = weighted 3 (bilinear w.val v.val) k)
    (rm : ∀ k, R k = weighted 3 (bilinear w.val w.val) k) :
    (inner ℂ (unweight W) (unweight P)).re + (inner ℂ (unweight W) (unweight Q)).re =
      -(inner ℂ (unweight V) (unweight R)).re := by
  have plus (k : Lattice) : (P + Q + R) k =
      weighted 3 (bilinear (addKick v w).val (addKick v w).val) k := by
    have h := subtract_vector_fields v.val w.val (conv v v) (conv v w) (conv w v) (conv w w) k
    rw [zero,Pi.zero_apply,sub_zero] at h
    change P k + Q k + R k = weighted 3 (bilinear (v.val+w.val) (v.val+w.val)) k
    rw [pm,qm,rm]
    simp [weighted,h,smul_add]
  let n := stateDifference (Wave.cosine shear 0) w
  have nv : n.val = -w.val := by
    change (Wave.cosine shear 0).val - w.val = _
    rw [show (Wave.cosine shear 0).val = 0 by
      funext k; simp [Wave.cosine, Wave.harmonic, Wave.rows],zero_sub]
  have minus (k : Lattice) : (-P + -Q + R) k =
      weighted 3 (bilinear (stateDifference v w).val (stateDifference v w).val) k := by
    have h := subtract_vector_fields v.val n.val (conv v v) (conv v n) (conv n v) (conv n n) k
    rw [zero,Pi.zero_apply,sub_zero,nv,neg_left,neg_right,neg_right,neg_left,neg_neg,
      ← sub_eq_add_neg] at h
    change -P k + -Q k + R k = weighted 3 (bilinear (v.val-w.val) (v.val-w.val)) k
    rw [pm,qm,rm]
    simp [weighted,h,smul_add]
  have pos := self_advection (addKick v w).property.1 (addKick v w).property.2
    (E := V + W) (by intro k; change V k + W k = weighted 3 (v.val+w.val) k
                     simp [vm,wm,weighted,smul_add]) plus
  have neg := self_advection (stateDifference v w).property.1 (stateDifference v w).property.2
    (E := V - W) (by intro k; change V k - W k = weighted 3 (v.val-w.val) k
                     simp [vm,wm,weighted,smul_sub]) minus
  simp only [map_add,map_neg,map_sub,inner_sub_left,inner_add_left,inner_add_right,
    inner_neg_right,Complex.add_re,Complex.sub_re,Complex.neg_re] at pos neg
  linarith

private theorem shear_pair (H : ℝ) (v w : State) (hv : v = Wave.cosine shear H)
    (V R : Hilbert) (vm : ∀ k, V k = weighted 3 v.val k)
    (rm : ∀ k, R k = weighted 3 (bilinear w.val w.val) k) :
    (inner ℂ (unweight V) (unweight R)).re = H * (bilinear w.val w.val shear.k 0).re := by
  have legal := MildState.product_admissible w.property.1 w.property.1 (conv w w)
  have x := unweight_modes v.property.1.1 vm
  have y := unweight_modes legal.1 rm
  change (∑' k, inner ℂ (unweight V k) (unweight R k)).re = _
  simp only [x,y,hv,Wave.cosine,Wave.harmonic]
  rw [tsum_eq_sum (s := {shear.k,-shear.k}) (by
    intro k hk; rw [Wave.rows_off shear _ hk,inner_zero_left]),
    Finset.sum_pair shear.ne_neg,Wave.rows_pos,Wave.rows_neg,legal.2.1]
  rw [show star ((H:ℂ)/2) = (H:ℂ)/2 by simp]
  simp [shear,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,conjVec,-Complex.ofReal_ofNat,
    show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.div_ofReal_im]
  ring

private def pair {u v : ℝ → Coeffs} {U V : ℝ → Hilbert} {t : ℝ}
    (s : SuccessorStrong.ExactAt u U t) (r : SuccessorStrong.ExactAt v V t) :
    StrongPairAt U V t 1 where
  ref := v t
  err := u t-v t
  ref_admissible := r.legal
  err_admissible := SuccessorStrong.admissible_sub s.legal r.legal
  ref5 := r.spatial
  err5 := SuccessorStrong.regular_sub s.spatial r.spatial
  exact_mode k := by rw [add_sub_cancel]; exact s.mode k
  reference_mode := r.mode
  du := s.du
  dv := r.du
  residual := 0
  du_right := s.right
  dv_right := r.right
  exact_equation k := by rw [add_sub_cancel]; exact s.equation k
  reference_equation k := by rw [show (0 : Hilbert) k = 0 from rfl,add_zero]; exact r.equation k

/-- Keep the dissipation of at least one unit per nonzero wave. -/
theorem damped_work_rate (x y : State) {t H : ℝ} (ht : 0 ≤ t)
    (lx : before (PeriodicIVP.flow.limit x) t) (ly : before (PeriodicIVP.flow.limit y) t)
    (hy : PeriodicIVP.flow.value y t = Wave.cosine shear H) :
    let U := fun r => hilbert3 (PeriodicIVP.flow.value x r)
    let V := fun r => hilbert3 (PeriodicIVP.flow.value y r)
    let E := fun r => ‖unweight (U r - V r)‖^2
    ∃ D, HasDerivWithinAt E D (Ici t) t ∧ D ≤ (-2 + 2*|H|) * E t := by
  intro U V E
  let p := pair (PeriodicIVP.flow.equation x t ht lx) (PeriodicIVP.flow.equation y t ht ly)
  let v := PeriodicIVP.flow.value y t
  let w := stateDifference (PeriodicIVP.flow.value x t) v
  let q := p.errorEquation
  let : InnerProductSpace ℝ Hilbert := InnerProductSpace.rclikeToReal ℂ Hilbert
  have der := (unweight.hasFDerivAt.comp_hasDerivWithinAt t
    (p.du_right.fun_sub p.dv_right)).norm_sq
  refine ⟨_,der,?_⟩
  change 2 * (inner ℂ (unweight (U t - V t)) (unweight (p.du-p.dv))).re ≤ _
  have heat := diffusion_work (unweight (U t - V t)) (unweight q.lap)
    ((unweight_modes w.property.1.1 q.error_mode 0).trans w.property.1.1) (fun k => by
      rw [unweight_apply,q.lap_mode,unweight_apply,smul_comm])
  have cancel := polarization v w (by rw [show v = _ from hy,Wave.cosine_bilinear])
    (V t) (U t-V t) q.ve q.ev q.ee (fun _ => rfl) q.error_mode q.ve_mode q.ev_mode q.ee_mode
  rw [shear_pair H v w hy (V t) q.ee (fun _ => rfl) q.ee_mode] at cancel
  have self := self_advection w.property.1 w.property.2 (E := U t - V t) q.error_mode q.ee_mode
  have same : E t = energy w := by
    apply congrArg (· ^ 2)
    exact unweight_norm w.property.1.1 q.error_mode
  have cost := (neg_le_abs (H * (bilinear w.val w.val shear.k 0).re)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (shear_load w) (abs_nonneg H) :
      |H * (bilinear w.val w.val shear.k 0).re| ≤ |H| * energy w)
  have eq : p.du-p.dv = q.lap + q.ve + q.ev + q.ee := by
    simpa only [one_smul,show p.residual = 0 from rfl,sub_zero] using q.equation
  rw [eq,same]
  simp only [map_add,inner_add_right,Complex.add_re,self,add_zero]
  change (inner ℂ (unweight (U t - V t)) (unweight q.lap)).re ≤ -E t at heat
  rw [same] at heat
  linarith only [heat,cancel,cost]

theorem work_rate (x y : State) {t H : ℝ} (ht : 0 ≤ t)
    (lx : before (PeriodicIVP.flow.limit x) t) (ly : before (PeriodicIVP.flow.limit y) t)
    (hy : PeriodicIVP.flow.value y t = Wave.cosine shear H) :
    let U := fun r => hilbert3 (PeriodicIVP.flow.value x r)
    let V := fun r => hilbert3 (PeriodicIVP.flow.value y r)
    let E := fun r => ‖unweight (U r - V r)‖^2
    ∃ D, HasDerivWithinAt E D (Ici t) t ∧ D ≤ 2*|H| * E t := by
  obtain ⟨D,der,bound⟩ := damped_work_rate x y ht lx ly hy
  exact ⟨D,der,bound.trans (mul_le_mul_of_nonneg_right
    (add_le_of_nonpos_left (by norm_num)) (sq_nonneg _))⟩

end
end APulso.Trip
