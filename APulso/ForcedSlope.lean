import APulso.Arc
import APulso.BrocotRise
import APulso.TailExchange

/-! On any attained interval, the applied force and initial kinetic
energy pay for the time integral of the full squared slope. -/

namespace APulso.Arc
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {s t H : ℝ} {u g : ℝ → State}

/-- Right derivatives of all the modes determine the Hilbert derivative
in the interior when both the path and the proposed rate are continuous. -/
private theorem hilbert_deriv {X D : ℝ → Hilbert}
    (cx : ContinuousOn X (Icc s t)) (cd : ContinuousOn D (Icc s t))
    (law : ∀ x ∈ Ico s t, ∀ k, HasDerivWithinAt (fun r => X r k) (D x k) (Ici x) x)
    {r : ℝ} (hr : r ∈ Ioo s t) : HasDerivAt X (D r) r := by
  have eq (a : ℝ) (ha : a ∈ Icc s t) : (∫ x in s..a, D x) = X a - X s := by
    apply lp.ext
    funext k
    let read := lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k
    have sub : Icc s a ⊆ Icc s t := Icc_subset_Icc_right ha.2
    change read (∫ x in s..a, D x) = read (X a - X s)
    rw [← read.intervalIntegral_comp_comm ((cd.mono sub).intervalIntegrable_of_Icc ha.1),
      map_sub]
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ha.1
      (read.continuous.comp_continuousOn (cx.mono sub))
      (fun x hx => (law x ⟨hx.1.le,hx.2.trans_le ha.2⟩ k).Ioi_of_Ici)
      ((read.continuous.comp_continuousOn (cd.mono sub)).intervalIntegrable_of_Icc ha.1)
  have ci := cd.mono Ioo_subset_Icc_self
  have d := intervalIntegral.integral_hasDerivAt_right
    ((cd.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    (ci.stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (ci.continuousAt (isOpen_Ioo.mem_nhds hr))
  apply (d.add_const (X s)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with a ha
  rw [eq a (Ioo_subset_Icc_self ha), sub_add_cancel]

private theorem lower_pair (X Y : Hilbert) {a b c d : ℕ} (e : a+b = c+d) :
    inner ℂ (lowerOperator a X) (lowerOperator b Y) =
    inner ℂ (lowerOperator c X) (lowerOperator d Y) := by
  apply tsum_congr
  intro k
  change inner ℂ ((↑((length k ^ a)⁻¹) : ℂ) • X k) ((↑((length k ^ b)⁻¹) : ℂ) • Y k) =
    inner ℂ ((↑((length k ^ c)⁻¹) : ℂ) • X k) ((↑((length k ^ d)⁻¹) : ℂ) • Y k)
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← mul_inv, ← pow_add, show b+a = d+c by omega]

private def transport (v : State) : Hilbert :=
  lowerOperator 2 (MildState.product (mild v) (mild v) : Hilbert)

private theorem transport_mode (v : State) (k : Lattice) :
    transport v k = bilinear v.val v.val k := by
  have h := MildState.product_modes (mild v) (mild v) k
  rw [raw_mild] at h
  change (length k ^ 2)⁻¹ • ((MildState.product (mild v) (mild v) : Hilbert) k) = _
  rw [h,weighted]
  by_cases hz : k = 0
  · have conv := MildState.raw_converges (mild v) (mild v)
    rw [raw_mild] at conv
    rw [hz,(MildState.product_admissible v.property.1 v.property.1 conv).1,smul_zero,smul_zero]
  exact inv_smul_smul₀ (pow_ne_zero _ (zero_lt_one.trans_le (frequency_gap hz)).ne') _

private def velocity (v : State) := lowerOperator 3 (hilbert3 v)

private theorem velocity_mode (v : State) (k : Lattice) : velocity v k = v.val k :=
  PeriodicL2.unweight_modes (E := hilbert3 v) v.property.1.1 (fun _ => rfl) k

private theorem transport_work (v : State) : (inner ℂ (velocity v) (transport v)).re = 0 := by
  change (∑' k, inner ℂ (velocity v k) (transport v k)).re = _
  rw [Complex.re_tsum (lp.summable_inner ..)]
  simp_rw [velocity_mode,transport_mode]
  exact (rowWork_sum_zero v).2

private theorem velocity_deriv (hu : Arc u (fun x => (g x).val) s t)
    (hg : ContinuousOn (fun x => hilbert3 (g x)) (Icc s t)) {r : ℝ} (hr : r ∈ Ioo s t) :
    HasDerivAt (fun x => velocity (u x))
      (transport (u r) - lowerOperator 1 (hilbert3 (u r)) + velocity (g r)) r := by
  have cm : ContinuousOn (fun x => mild (u x)) (Icc s t) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hu.regular
  have cp : ContinuousOn (fun x => transport (u x)) (Icc s t) :=
    (lowerOperator 2).continuous.comp_continuousOn
      (MildState.space.subtypeL.continuous.comp_continuousOn
        (MildState.bounded_product.continuous.comp_continuousOn (cm.prodMk cm)))
  refine hilbert_deriv ((lowerOperator 3).continuous.comp_continuousOn hu.regular)
    ((cp.sub ((lowerOperator 1).continuous.comp_continuousOn hu.regular)).add
      ((lowerOperator 3).continuous.comp_continuousOn hg)) ?_ hr
  intro x hx k
  have lap : lowerOperator 1 (hilbert3 (u x)) k = length k ^ 2 • (u x).val k := by
    change (length k ^ 1)⁻¹ • (length k ^ 3 • (u x).val k) = _
    by_cases h : length k = 0
    · simp [h]
    rw [smul_smul]
    congr 1
    field_simp
  change HasDerivWithinAt (fun y => velocity (u y) k)
    (transport (u x) k - lowerOperator 1 (hilbert3 (u x)) k + velocity (g x) k) _ _
  simp only [velocity_mode,transport_mode,lap]
  apply (hu.equation x hx k).congr_deriv
  simp [vectorField,PeriodicStability.laplacian,sub_eq_neg_add]

private theorem velocity_norm (v : State) : ‖velocity v‖ ^ 2 = energy v :=
  congrArg (· ^ 2) (PeriodicL2.unweight_norm v.property.1.1 (fun _ => rfl))

private theorem slope_norm (v : State) :
    ‖lowerOperator 2 (hilbert3 v)‖ ^ 2 = slopeSize v := by
  have h := lower_operator_norm v (by decide : 1 ≤ 3)
  rw [show 3-1 = 2 by decide] at h
  rw [h,slopeSize]

theorem slope_cont {f : ℝ → Coeffs} (hu : Arc u f s t) :
    ContinuousOn (fun x => slopeSize (u x)) (Icc s t) :=
  (((lowerOperator 2).continuous.comp_continuousOn hu.regular).norm.pow 2).congr
    (fun _ _ => (slope_norm _).symm)

/-- Work of the applied force. Moving one derivative to the velocity
leaves an inverse derivative on the forcing. -/
def forceWork (v w : State) : ℝ :=
  (inner ℂ (lowerOperator 2 (hilbert3 v)) (lowerOperator 4 (hilbert3 w))).re

theorem energy_rate (hu : Arc u (fun x => (g x).val) s t)
    (hg : ContinuousOn (fun x => hilbert3 (g x)) (Icc s t)) {r : ℝ} (hr : r ∈ Ioo s t) :
    HasDerivAt (fun x => energy (u x)) (2 * (forceWork (u r) (g r) - slopeSize (u r))) r := by
  let : InnerProductSpace ℝ Hilbert := InnerProductSpace.rclikeToReal ℂ Hilbert
  have h := (hu.velocity_deriv hg hr).norm_sq
  change HasDerivAt (fun x => ‖velocity (u x)‖ ^ 2)
    (2 * (inner ℂ (velocity (u r))
      (transport (u r) - lowerOperator 1 (hilbert3 (u r)) + velocity (g r))).re) r at h
  simp_rw [velocity_norm] at h
  apply h.congr_deriv
  rw [inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re,transport_work]
  unfold velocity forceWork
  rw [lower_pair _ _ (show 3+1 = 2+2 by decide), lower_pair _ _ (show 3+3 = 2+4 by decide),
    show (inner ℂ (lowerOperator 2 (hilbert3 (u r))) (lowerOperator 2 (hilbert3 (u r)))).re =
      slopeSize (u r) from (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans (slope_norm _)]
  ring

private theorem forceWork_cont (hu : Arc u (fun x => (g x).val) s t)
    (hg : ContinuousOn (fun x => hilbert3 (g x)) (Icc s t)) :
    ContinuousOn (fun x => forceWork (u x) (g x)) (Icc s t) :=
  Complex.continuous_re.comp_continuousOn
    (((lowerOperator 2).continuous.comp_continuousOn hu.regular).inner
      ((lowerOperator 4).continuous.comp_continuousOn hg))

/-- Kinetic energy balance, with no factor one half in the energy. -/
theorem energy_balance (hu : Arc u (fun x => (g x).val) s t) (st : s ≤ t)
    (hg : ContinuousOn (fun x => hilbert3 (g x)) (Icc s t)) :
    energy (u t) + 2 * (∫ x in s..t, slopeSize (u x)) =
      energy (u s) + 2 * (∫ x in s..t, forceWork (u x) (g x)) := by
  have ce : ContinuousOn (fun x => energy (u x)) (Icc s t) :=
    (((lowerOperator 3).continuous.comp_continuousOn hu.regular).norm.pow 2).congr
      (fun _ _ => (velocity_norm _).symm)
  have cw := hu.forceWork_cont hg
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le st ce
    (fun x hx => (hu.energy_rate hg hx).hasDerivWithinAt)
    (((cw.sub hu.slope_cont).const_mul 2).intervalIntegrable_of_Icc st)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (cw.intervalIntegrable_of_Icc st) (hu.slope_cont.intervalIntegrable_of_Icc st)] at h
  linarith only [h]

/-- One copy of the squared slope absorbs the force work. -/
theorem slope_bound (hu : Arc u (fun x => (g x).val) s t) (st : s ≤ t)
    (hg : ContinuousOn (fun x => hilbert3 (g x)) (Icc s t)) :
    energy (u t) + (∫ x in s..t, slopeSize (u x)) ≤
      energy (u s) + ∫ x in s..t, ‖lowerOperator 4 (hilbert3 (g x))‖ ^ 2 := by
  have cf : ContinuousOn (fun x => ‖lowerOperator 4 (hilbert3 (g x))‖ ^ 2) (Icc s t) :=
    ((lowerOperator 4).continuous.comp_continuousOn hg).norm.pow 2
  have le := intervalIntegral.integral_mono_on (μ := volume) st
    (g := fun x => slopeSize (u x) + ‖lowerOperator 4 (hilbert3 (g x))‖ ^ 2)
    (((hu.forceWork_cont hg).const_mul 2).intervalIntegrable_of_Icc st)
    ((hu.slope_cont.add cf).intervalIntegrable_of_Icc st) (by
      intro x _
      have sq := sq_nonneg ‖lowerOperator 2 (hilbert3 (u x)) - lowerOperator 4 (hilbert3 (g x))‖
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, slope_norm] at sq
      unfold forceWork
      linarith only [sq])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hu.slope_cont.intervalIntegrable_of_Icc st) (cf.intervalIntegrable_of_Icc st)] at le
  linarith only [hu.energy_balance st hg,le]

/-- Use just the prescribed force on the full interval to obtain a
single bound for all attained prefixes. -/
theorem slope_budget (hu : Arc u (fun x => (g x).val) s t) (st : s ≤ t) (th : t ≤ H)
    (hg : ContinuousOn (fun x => hilbert3 (g x)) (Icc s H)) :
    (∫ x in s..t, slopeSize (u x)) ≤
      energy (u s) + ∫ x in s..H, ‖lowerOperator 4 (hilbert3 (g x))‖ ^ 2 := by
  let F (x : ℝ) := ‖lowerOperator 4 (hilbert3 (g x))‖ ^ 2
  have cf : ContinuousOn F (Icc s H) := ((lowerOperator 4).continuous.comp_continuousOn hg).norm.pow 2
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((cf.mono (Icc_subset_Icc_right th)).intervalIntegrable_of_Icc st)
    ((cf.mono (Icc_subset_Icc_left st)).intervalIntegrable_of_Icc th)
  have nn := intervalIntegral.integral_nonneg (μ := volume) (f := F) th (fun _ _ => sq_nonneg _)
  have h := hu.slope_bound st (hg.mono (Icc_subset_Icc_right th))
  unfold F at split nn
  linarith only [h,energy_nn (u t),split,nn]

end
end APulso.Arc
