import APulso.ForcedSlope
import APulso.RelayOpen

/-! The half-derivative balance on an attained forced arc.
Pair the difference quotient of the unweighted velocity with the
sum of the two velocities weighted by one frequency. Only continuity
is needed for the latter factor. -/

namespace APulso.RelayBalanceX
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot RelayRoots Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {s t : ℝ} {u g : ℝ → State}

/-- The continuous path with all three frequency weights removed. -/
def plain (v : State) : Hilbert := lowerOperator 3 (hilbert3 v)

/-- The nonlinear term, also without frequency weights. -/
def nonlinear (v : State) : Hilbert :=
  lowerOperator 2 (MildState.product (mild v) (mild v) : Hilbert)

/-- Public version of the velocity derivative used by the energy law. -/
theorem velocity_rate (arc : Arc u (fun r => (g r).val) s t)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s t)) {r : ℝ} (hr : r ∈ Ioo s t) :
    HasDerivAt (fun x => plain (u x))
      (nonlinear (u r) - lowerOperator 1 (hilbert3 (u r)) + plain (g r)) r :=
  arc.velocity_deriv cg hr

private def first (v : State) := lowerOperator 2 (hilbert3 v)

theorem plain_mode (v : State) (k : Lattice) : plain v k = v.val k :=
  PeriodicL2.unweight_modes (E := hilbert3 v) v.property.1.1 (fun _ => rfl) k

private theorem first_mode (v : State) (k : Lattice) : first v k = length k • v.val k := by
  change (length k ^ 2)⁻¹ • (length k ^ 3 • v.val k) = _
  by_cases h : length k = 0
  · simp [h]
  rw [smul_smul]
  congr 1
  field_simp

theorem nonlinear_mode (v : State) (k : Lattice) :
    nonlinear v k = bilinear v.val v.val k := by
  have h := MildState.product_modes (mild v) (mild v) k
  rw [raw_mild] at h
  change (length k ^ 2)⁻¹ • ((MildState.product (mild v) (mild v) : Hilbert) k) = _
  rw [h,weighted]
  by_cases z : k = 0
  · rw [z, (nonlinear_legal v).1,smul_zero,smul_zero]
  exact inv_smul_smul₀ (pow_ne_zero _ (zero_lt_one.trans_le (frequency_gap z)).ne') _

private theorem pair (v : State) (d : Hilbert) :
    HasSum (fun k => length k * SupplyBound.along (v.val k) (d k))
      (inner ℂ (first v) d).re := by
  refine (Complex.hasSum_re (lp.summable_inner (𝕜 := ℂ) (first v) d).hasSum).congr_fun ?_
  intro k
  rw [first_mode, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  rfl

private theorem diagonal (v : State) : (inner ℂ (first v) (plain v)).re = X v := by
  rw [← (pair v (plain v)).tsum_eq]
  apply tsum_congr
  intro k
  exact congrArg (length k * ·) (by rw [plain_mode]; exact inner_self_eq_norm_sq (𝕜 := ℂ) (v.val k))

private theorem exchange (v w : State) :
    (inner ℂ (first v) (plain w)).re = (inner ℂ (first w) (plain v)).re := by
  rw [← (pair v (plain w)).tsum_eq, ← (pair w (plain v)).tsum_eq]
  apply tsum_congr
  intro k
  rw [plain_mode, plain_mode, SupplyBound.along, SupplyBound.along,
    ← inner_conj_symm, Complex.conj_re]

private theorem damping (v : State) :
    (inner ℂ (first v) (lowerOperator 1 (hilbert3 v))).re = Z v := by
  rw [← (pair v (lowerOperator 1 (hilbert3 v))).tsum_eq]
  apply tsum_congr
  intro k
  have h : lowerOperator 1 (hilbert3 v) k = length k ^ 2 • v.val k := by
    change (length k ^ 1)⁻¹ • (length k ^ 3 • v.val k) = _
    by_cases z : length k = 0
    · simp [z]
    rw [smul_smul]
    congr 1
    field_simp
  rw [h, SupplyBound.along, ← Complex.coe_smul, inner_smul_right,
    Complex.re_ofReal_mul, show (inner ℂ (v.val k) (v.val k)).re = ‖v.val k‖^2
      from inner_self_eq_norm_sq (𝕜 := ℂ) (v.val k)]
  ring

private theorem product (v : State) :
    (inner ℂ (first v) (nonlinear v)).re = ∑' k, SupplyRoots.production v k := by
  rw [← (pair v (nonlinear v)).tsum_eq]
  apply tsum_congr
  intro k
  rw [nonlinear_mode]
  rfl

/-- Force contribution to the half-derivative balance. -/
def work (v w : State) := ∑' k, length k * SupplyBound.along (v.val k) (w.val k)

private theorem forced (v w : State) : (inner ℂ (first v) (plain w)).re = work v w := by
  rw [← (pair v (plain w)).tsum_eq]
  apply tsum_congr
  intro k
  rw [plain_mode]

theorem work_sum (v w : State) :
    HasSum (fun k => length k * SupplyBound.along (v.val k) (w.val k)) (work v w) := by
  rw [← forced]
  exact (pair v (plain w)).congr_fun (fun k => by rw [plain_mode])

/-- One power of frequency on the force side can be dropped by the
frequency gap. Work is signed, so we first bound its square. -/
theorem work_sq (v w : State) : work v w ^ 2 ≤ Z v * energy w := by
  have hw : HasSum (fun k => ‖w.val k‖^2) (energy w) := by
    simpa [profile, energy_eq] using squares w 0 (by decide)
  refine le_of_tendsto_of_tendsto ((work_sum v w).pow 2) (Tendsto.mul (Z_sum v) hw)
    (Eventually.of_forall fun S => ?_)
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  · exact fun _ _ => sq_nonneg _
  intro k _
  by_cases hk : k = 0
  · simp [hk, v.property.1.1, SupplyBound.along]
  have h := (Complex.abs_re_le_norm (inner ℂ (v.val k) (w.val k))).trans
    (norm_inner_le_norm ..)
  have le := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at le
  rw [SupplyBound.along, mul_pow]
  exact (mul_le_mul (pow_le_pow_right₀ (frequency_gap hk) (by decide : 2 ≤ 3)) le
    (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)

theorem work_bound (v w : State) :
    |work v w| ≤ Real.sqrt (Z v) * Real.sqrt (energy w) := by
  rw [← Real.sqrt_mul (Z_nn v)]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact work_sq v w)

theorem production_cont {f : ℝ → Coeffs} (arc : Arc u f s t) :
    ContinuousOn (fun x => ∑' k, SupplyRoots.production (u x) k) (Icc s t) := by
  have cm : ContinuousOn (fun x => mild (u x)) (Icc s t) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr arc.regular
  have cp : ContinuousOn (fun x => nonlinear (u x)) (Icc s t) :=
    (lowerOperator 2).continuous.comp_continuousOn
      (MildState.space.subtypeL.continuous.comp_continuousOn
        (MildState.bounded_product.continuous.comp_continuousOn (cm.prodMk cm)))
  have cw : ContinuousOn (fun x => first (u x)) (Icc s t) :=
    (lowerOperator 2).continuous.comp_continuousOn arc.regular
  exact (Complex.continuous_re.comp_continuousOn (cw.inner (𝕜 := ℂ) cp)).congr
    (fun x _ => (product (u x)).symm)

theorem work_cont {f : ℝ → Coeffs} (arc : Arc u f s t)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s t)) :
    ContinuousOn (fun x => work (u x) (g x)) (Icc s t) := by
  have cw : ContinuousOn (fun x => first (u x)) (Icc s t) :=
    (lowerOperator 2).continuous.comp_continuousOn arc.regular
  have cf : ContinuousOn (fun x => plain (g x)) (Icc s t) :=
    (lowerOperator 3).continuous.comp_continuousOn cg
  exact (Complex.continuous_re.comp_continuousOn (cw.inner (𝕜 := ℂ) cf)).congr
    (fun x _ => (forced (u x) (g x)).symm)

private theorem difference (u : ℝ → State) (r x : ℝ) :
    slope (fun a => X (u a)) r x =
      (inner ℂ (first (u x) + first (u r)) (slope (fun a => plain (u a)) r x)).re := by
  have law (a : ℝ) (w : Hilbert) : a • w = (a : ℂ) • w := by
    apply lp.ext
    funext k
    change a • w k = (a : ℂ) • w k
    rw [Complex.coe_smul]
  rw [slope_def_module, smul_eq_mul, slope_def_module, law,
    inner_smul_right,Complex.re_ofReal_mul,inner_add_left,inner_sub_right,inner_sub_right,
    Complex.add_re,Complex.sub_re,Complex.sub_re,diagonal,diagonal,exchange (u r) (u x)]
  ring

/-- Exact forced balance at every interior date. The multiplier is
applied to the continuous velocity, never to its derivative. -/
theorem rate (arc : Arc u (fun r => (g r).val) s t)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s t)) {r : ℝ} (hr : r ∈ Ioo s t) :
    HasDerivAt (fun x => X (u x)) (2 * ((∑' k, SupplyRoots.production (u r) k) +
      work (u r) (g r) - Z (u r))) r := by
  have ca : ContinuousOn (fun x => first (u x)) (Icc s t) :=
    (lowerOperator 2).continuous.comp_continuousOn arc.regular
  have h : Tendsto (fun x => first (u x) + first (u r)) (𝓝[≠] r)
      (𝓝 (first (u r) + first (u r))) :=
    (((ca.continuousAt (Icc_mem_nhds hr.1 hr.2)).tendsto.mono_left nhdsWithin_le_nhds).add
      tendsto_const_nhds)
  have d := (velocity_rate arc cg hr).tendsto_slope
  have lim := (Complex.continuous_re.tendsto _).comp (h.inner (𝕜 := ℂ) d)
  have dx : HasDerivAt (fun x => X (u x))
      (inner ℂ (first (u r) + first (u r))
        (nonlinear (u r) - lowerOperator 1 (hilbert3 (u r)) + plain (g r))).re r :=
    hasDerivAt_iff_tendsto_slope.mpr (lim.congr (fun x => (difference u r x).symm))
  apply dx.congr_deriv
  rw [inner_add_left, inner_add_right, inner_sub_right, Complex.add_re, Complex.add_re,
    Complex.sub_re, product, damping, forced]
  ring

theorem balance (arc : Arc u (fun r => (g r).val) s t) (st : s ≤ t)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s t)) :
    X (u t) + 2 * (∫ r in s..t, Z (u r)) =
      X (u s) + 2 * (∫ r in s..t, ((∑' k, SupplyRoots.production (u r) k) +
        work (u r) (g r))) := by
  have cw : ContinuousOn (fun x => (∑' k, SupplyRoots.production (u x) k) +
      work (u x) (g x)) (Icc s t) := (production_cont arc).add (work_cont arc cg)
  have cz := RelayOpen.Z_cont arc
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le st (RelayOpen.X_cont arc)
    (fun _ hr => (rate arc cg hr).hasDerivWithinAt)
    (((cw.sub cz).const_mul 2).intervalIntegrable_of_Icc st)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (cw.intervalIntegrable_of_Icc st) (cz.intervalIntegrable_of_Icc st)] at h
  linarith only [h]

/-- Divide the actual balance by 1+X before integrating, as needed
to compare the critical excess in (50) across attained prefixes. -/
theorem log_balance (arc : Arc u (fun r => (g r).val) s t) (st : s ≤ t)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s t)) :
    (∫ r in s..t, 2 * ((∑' k, SupplyRoots.production (u r) k) +
        work (u r) (g r) - Z (u r)) / (1 + X (u r))) =
      Real.log (1 + X (u t)) - Real.log (1 + X (u s)) := by
  have nz (r) : 1 + X (u r) ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (X_nn _)).ne'
  have cx : ContinuousOn (fun x => 1 + X (u x)) (Icc s t) :=
    continuousOn_const.add (RelayOpen.X_cont arc)
  have cr := ((production_cont arc).add (work_cont arc cg)).sub (RelayOpen.Z_cont arc)
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le st
    (cx.log (fun r _ => nz r))
    (fun r hr => (((rate arc cg hr).const_add 1).log (nz r)).hasDerivWithinAt)
    (((cr.const_mul 2).div cx (fun r _ => nz r)).intervalIntegrable_of_Icc st)

end
end APulso.RelayBalanceX
