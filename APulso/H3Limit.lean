import APulso.Observations
import APulso.PaidMesh
import APulso.CommonForce

/-! Transfer the H³ estimate from finite meshes. The available convergence
is only in W₋₁, but pointwise convergence of Fourier rows suffices for
lower semicontinuity of the Hilbert norm. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set Filter
open scoped Topology
noncomputable section

theorem tendsto_row_of_minusOne {ι : Type*} {l : Filter ι} {y : ι → State} {a : State}
    (lim : Tendsto (fun i => minusOne ((y i).val - a.val)) l (𝓝 0)) (k : Lattice) :
    Tendsto (fun i => (y i).val k) l (𝓝 (a.val k)) := by
  by_cases hk : k = 0
  · subst k
    simp only [(y _).property.1.1, a.property.1.1]
    exact tendsto_const_nhds
  have pos := zero_lt_one.trans_le (frequency_gap hk)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have upper := lim.const_mul (length k)
  rw [mul_zero] at upper
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) upper
  have row := NegativeBound.state (stateDifference (y i) a) {k}
  rw [Finset.sum_singleton] at row
  change (length k)⁻¹ * ‖(y i).val k - a.val k‖ ≤ _ at row
  rw [dist_eq_norm]
  exact (inv_mul_le_iff₀ pos).mp row

namespace Arc
variable {g v : ℝ → State} {H K s t : ℝ}

private theorem h3_zero (hv : Arc v (fun x => (g x).val) 0 H) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (bound : ∀ x ∈ Icc 0 H, ‖hilbert3 (g x)‖ ≤ K) :
    arcWeight v 0 H ^ 32 * ‖hilbert3 (v H)‖ ≤ ‖hilbert3 (v 0)‖ + K*H := by
  obtain ⟨F,data⟩ := Primitive.has_input g hH cg
  obtain ⟨size,fine,p,y,w,eq⟩ := hv.approximations hH data
  obtain ⟨terminal,spent⟩ := Mesh.observations p fine data hv w eq
  have discount : Tendsto (fun i => (w i).weight) atTop (𝓝 (arcWeight v 0 H)) := by
    have act := spent H (right_mem_Icc.mpr hH)
    apply (Real.continuous_exp.continuousAt.tendsto.comp act.neg).congr'
    refine Eventually.of_forall fun i => ?_
    have clock := ((p i).realized _ (w i) (eq i)).1
    simp only [Function.comp_apply, History.accrued_end _ clock.le, History.weight]
  let Z (i : ℕ) := (w i).weight ^ 32 • hilbert3 (y i)
  let z := arcWeight v 0 H ^ 32 • hilbert3 (v H)
  have paid (i : ℕ) : ‖Z i‖ ≤ ‖hilbert3 (v 0)‖ + K*H := by
    unfold Z
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (w i).weight_pos.le _)]
    exact (p i).h3_paid hH cg bound le_rfl (w i) (eq i)
  have lim : Tendsto (fun i => ⇑(Z i)) atTop (𝓝 ⇑z) := by
    apply tendsto_pi_nhds.mpr
    intro k
    exact (discount.pow 32).smul (tendsto_const_nhds (x := length k ^ 3) |>.smul
      (tendsto_row_of_minusOne terminal k))
  have h := lp.norm_le_of_tendsto (F := Z) (f := z) (Eventually.of_forall paid) lim
  unfold z at h
  rwa [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (arcWeight_pos v 0 H).le _)] at h

/-- The action on the arc itself pays for its terminal H³ norm.
No a priori bound on the size of the action is required. -/
theorem h3_paid (hv : Arc v (fun x => (g x).val) s t) (st : s ≤ t)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc s t))
    (bound : ∀ x ∈ Icc s t, ‖hilbert3 (g x)‖ ≤ K) :
    arcWeight v s t ^ 32 * ‖hilbert3 (v t)‖ ≤ ‖hilbert3 (v s)‖ + K*(t-s) := by
  have sub : MapsTo (fun x => s+x) (Icc 0 (t-s)) (Icc s t) :=
    fun x hx => ⟨le_add_of_nonneg_right hx.1, by linarith only [hx.2]⟩
  have h := h3_zero (g := fun x => g (s+x)) hv.shift (sub_nonneg.mpr st)
    (cg.comp (by fun_prop) sub) (fun _ hx => bound _ (sub hx))
  simpa only [shift_weight,add_zero,add_sub_cancel] using h

end Arc
end
end APulso
