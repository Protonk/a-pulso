import APulso.Arc
import APulso.CoastDistance

/-! Two regular arcs driven by the same force obey an intrinsic
discounted comparison. The force cancels before any Fourier norms are
taken, so no control of its size or of its primitive is required. -/

namespace APulso.Arc
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set
noncomputable section

variable {u v : ℝ → State} {f : ℝ → Coeffs} {s t T : ℝ}

theorem subarc (hu : Arc u f s t) {a b : ℝ} (ha : s ≤ a) (hb : b ≤ t) : Arc u f a b :=
  ⟨hu.regular.mono (Icc_subset_Icc ha hb), fun x hx =>
    hu.equation x ⟨ha.trans hx.1, hx.2.trans_le hb⟩⟩

theorem shift (hu : Arc u f s t) : Arc (fun x => u (s+x)) (fun x => f (s+x)) 0 (t-s) := by
  have sub : MapsTo (fun x => s+x) (Icc 0 (t-s)) (Icc s t) :=
    fun x hx => ⟨le_add_of_nonneg_right hx.1, by linarith only [hx.2]⟩
  refine ⟨hu.regular.comp (by fun_prop) sub, ?_⟩
  intro x hx k
  have hx' : s+x ∈ Ico s t := ⟨le_add_of_nonneg_right hx.1, by linarith only [hx.2]⟩
  have d : HasDerivWithinAt (fun y => s+y) 1 (Ici x) x :=
    ((hasDerivAt_id x).const_add s).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using
    (hu.equation _ hx' k).scomp x d (fun y hy => show s+x ≤ s+y from add_le_add le_rfl hy)

/-- The difference equation has no forcing term, even if the individual
forces would have no finite Wiener bound. -/
theorem difference_equation (hu : Arc u f s t) (hv : Arc v f s t)
    {x : ℝ} (hx : x ∈ Ico s t) (k : Lattice) :
    HasDerivWithinAt (fun y => (v y).val k - (u y).val k)
      (vectorField 1 (v x).val k - vectorField 1 (u x).val k) (Ici x) x := by
  have e := (hv.equation x hx k).sub (hu.equation x hx k)
  rw [add_sub_add_right_eq_sub] at e
  exact e

/-- Price the difference of the two nonlinear terms against the
reference arc u and the difference itself. -/
theorem difference_integrated (hu : Arc u f s t) (hv : Arc v f s t) (st : s ≤ t) :
    let w := fun x => (v x).val - (u x).val
    minusOne (w t) + (∫ x in s..t, plusOne (w x)) ≤
      minusOne (w s) + ∫ x in s..t, wiener (u x).val * wiener (w x) + wiener (w x)^2 / 2 := by
  intro w
  let n x k := bilinear (v x).val (v x).val k - bilinear (u x).val (u x).val k
  let d x := stateDifference (v x) (u x)
  have cont := difference_cont hv.regular hu.regular
  have masses := difference_masses hv.regular hu.regular
  have cm := (path_masses hu.regular (fun x _ => (u x).property.1.1) (fun _ _ _ => rfl)).2.1
  have sums (x : ℝ) := summable_masses (d x).property.1.1
    (lower_order (d x).property.1.1 (by decide : 3 ≤ 5) (d x).property.2)
  apply integrated_wiener (w := w) (force := n) st
  · intro k
    let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
    apply (read.continuous.comp_continuousOn cont).congr
    exact fun x _ => (PeriodicL2.unweight_modes (d x).property.1.1 (fun _ => rfl) k).symm
  · exact (cm.mul masses.2.1).add ((masses.2.1.pow 2).div_const 2)
  · exact fun x _ => (sums x).1
  · exact fun x _ => (sums x).2.2
  · exact masses.2.2
  · intro x hx k
    convert! hu.difference_equation hv hx k using 1
    simp only [w, n, Pi.sub_apply, vectorField, PeriodicStability.laplacian, smul_sub, one_smul]
    abel
  · intro x _ S
    have price := wiener_difference (v x) (u x)
    exact (price.1.sum_le_tsum S (fun _ _ =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).trans price.2

private theorem compare_stopped (hu : Arc u f 0 T) (hv : Arc v f 0 T) (hT : 0 ≤ T)
    (stop : ∀ x ∈ Icc 0 T, minusOne ((v x).val - (u x).val) ≤ 1/3) :
    |arcWeight v 0 T - arcWeight u 0 T| +
      3 * arcWeight u 0 T * minusOne ((v T).val - (u T).val) ≤
      3 * minusOne ((v 0).val - (u 0).val) := by
  let A x := wiener (u x).val
  let B x := wiener (v x).val
  let w x := (v x).val - (u x).val
  have ca : ContinuousOn A (Icc 0 T) :=
    (path_masses hu.regular (fun x _ => (u x).property.1.1) (fun _ _ _ => rfl)).2.1
  have cb : ContinuousOn B (Icc 0 T) :=
    (path_masses hv.regular (fun x _ => (v x).property.1.1) (fun _ _ _ => rfl)).2.1
  have cw := difference_masses hv.regular hu.regular
  have dp := pathWeight_regular hT ca
  have dq := pathWeight_regular hT cb
  have bound := stopped_discount hT A B (fun x => minusOne (w x)) (fun x => wiener (w x))
    (fun x => plusOne (w x)) (fun _ => 0) (pathWeight A) (pathWeight B)
    ca cw.1 cw.2.1 cw.2.2 continuousOn_const dp.1 dq.1 (pathWeight_zero _) (pathWeight_zero _)
    (fun _ _ => ⟨tsum_nonneg (fun _ => norm_nonneg _), tsum_nonneg (fun _ => norm_nonneg _),
      minusOne_nonneg _, tsum_nonneg (fun _ => norm_nonneg _),
      tsum_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
      (pathWeight_pos _ _).le⟩)
    (fun x hx => ⟨wiener_interpolation (stateDifference (v x) (u x)),
      wiener_gap (v x) (u x), stop x hx⟩)
    dp.2 dq.2 (by
      intro a b ha ab hb
      simp only [add_zero]
      exact (hu.subarc ha hb).difference_integrated (hv.subarc ha hb) ab)
  rw [abs_sub_comm]
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at bound
  exact bound

private theorem compare_zero (hu : Arc u f 0 T) (hv : Arc v f 0 T) (hT : 0 ≤ T)
    (small : 3 * minusOne ((v 0).val - (u 0).val) < arcWeight u 0 T) :
    |arcWeight v 0 T - arcWeight u 0 T| +
      3 * arcWeight u 0 T * minusOne ((v T).val - (u T).val) ≤
      3 * minusOne ((v 0).val - (u 0).val) := by
  have mono := pathWeight_antitone
    (path_masses hu.regular (fun x _ => (u x).property.1.1) (fun _ _ _ => rfl)).2.1
  have lower (x : ℝ) (hx : x ∈ Icc 0 T) : arcWeight u 0 T ≤ arcWeight u 0 x :=
    mono hx (right_mem_Icc.mpr hT) hx.2
  apply hu.compare_stopped hv hT
  apply no_contact (difference_masses hv.regular hu.regular).1
  · have init : arcWeight u 0 0 = 1 := by simp [arcWeight]
    linarith only [small, lower 0 (left_mem_Icc.mpr hT), init]
  · intro x hx stop
    have bound := (hu.subarc le_rfl hx.2).compare_stopped (hv.subarc le_rfl hx.2) hx.1 stop
    apply (mul_lt_mul_iff_right₀ (show 0 < arcWeight u 0 x from Real.exp_pos _)).mp
    linarith only [bound, small, lower x hx, abs_nonneg (arcWeight v 0 x - arcWeight u 0 x)]

theorem shift_weight (u : ℝ → State) (s t : ℝ) :
    arcWeight (fun x => u (s+x)) 0 (t-s) = arcWeight u s t := by
  unfold arcWeight
  rw [intervalIntegral.integral_comp_add_left (fun x => wiener (u x).val ^ 2) s,
    add_zero, add_sub_cancel]

/-- The reference discount pays simultaneously for the error in the
discount and the terminal velocity. Smallness is relative to the
reference discount on this interval alone. -/
theorem compare (hu : Arc u f s t) (hv : Arc v f s t) (st : s ≤ t)
    (small : 3 * minusOne ((v s).val - (u s).val) < arcWeight u s t) :
    |arcWeight v s t - arcWeight u s t| +
      3 * arcWeight u s t * minusOne ((v t).val - (u t).val) ≤
      3 * minusOne ((v s).val - (u s).val) := by
  have h := hu.shift.compare_zero hv.shift (sub_nonneg.mpr st)
    (by rw [add_zero, shift_weight]; exact small)
  simpa only [shift_weight, add_zero, add_sub_cancel] using h

end
end APulso.Arc
