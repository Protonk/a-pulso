import APulso.Primitive
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! A quadratic translation starts with zero velocity. In one nonresonant
Fourier mode its accumulated input tends to zero, uniformly in the
stopping time on a compact interval. -/

namespace APulso
open Toromi.Sobolev Filter Set MeasureTheory Topology
noncomputable section

private theorem quadratic_point (a : ℝ → CVec) {t : ℝ} (ht : 0 ≤ t)
    (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun L : ℝ => ∫ s in (0:ℝ)..t,
      Complex.exp (Complex.I * (L * s^2 * c : ℝ)) • a s) atTop (𝓝 0) := by
  let d := -c / (2 * Real.pi)
  have hd : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by positivity)
  have hw : Tendsto (fun L : ℝ => L * d) atTop (cocompact ℝ) := by
    rcases hd.lt_or_gt with h | h
    · exact (tendsto_id.atTop_mul_const_of_neg h).mono_right atBot_le_cocompact
    · exact (tendsto_id.atTop_mul_const h).mono_right atTop_le_cocompact
  let A (u : ℝ) := (2 * Real.sqrt u)⁻¹ • a (Real.sqrt u)
  have lim := (Real.tendsto_integral_exp_smul_cocompact
    ((Ioc 0 (t^2)).indicator A)).comp hw
  refine lim.congr' (Eventually.of_forall fun L => ?_)
  let B (u : ℝ) := Real.fourierChar (-(u * (L*d))) • A u
  have sub : (∫ s in (0:ℝ)..t, (2*s) • B (s^2)) = ∫ u in (0:ℝ)..t^2, B u := by
    have q := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (a := 0) (b := t) (f := fun x : ℝ => x^2) (f' := fun x => 2*x) (g := B)
      (by fun_prop) (fun x _ => by simpa using (hasDerivAt_pow 2 x))
      (fun x hx => mul_nonneg (by norm_num) (by simpa [min_eq_left ht] using hx.1.le))
    simpa using q
  change (∫ u : ℝ, Real.fourierChar (-(u * (L*d))) • (Ioc 0 (t^2)).indicator A u) = _
  rw [← Set.indicator_smul, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (sq_nonneg t), ← sub]
  apply intervalIntegral.integral_congr_ae
  apply Eventually.of_forall
  intro s hs
  rw [uIoc_of_le ht] at hs
  have pos : 0 < s := hs.1
  have freq : 2 * Real.pi * -(s^2 * (L * d)) = L * s^2 * c := by
    dsimp [d]
    field_simp
  dsimp [B, A]
  rw [Circle.smul_def, Real.fourierChar_apply, freq, mul_comm _ Complex.I,
    Real.sqrt_sq pos.le, smul_comm, smul_inv_smul₀ (by positivity)]

/-- Uniform cancellation in one mode for any nonzero frequency. -/
theorem quadratic_uniform {T : ℝ} (a : ℝ → CVec) (ha : ContinuousOn a (Icc 0 T))
    (c : ℝ) (hc : c ≠ 0) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Icc 0 T,
      ‖∫ s in (0:ℝ)..t, Complex.exp (Complex.I * (L * s^2 * c : ℝ)) • a s‖ < ε := by
  let f (L s : ℝ) := Complex.exp (Complex.I * (L * s^2 * c : ℝ)) • a s
  let F (L t : ℝ) := ∫ s in (0:ℝ)..t, f L s
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image ha.norm
  have uniform : TendstoLocallyUniformlyOn F (fun _ => 0) atTop (Icc 0 T) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro r hr t ht
    have small : ∀ᶠ x : ℝ in 𝓝 t, M * |x-t| < r/2 :=
      (show Continuous (fun x : ℝ => M * |x-t|) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using half_pos hr))
    refine ⟨{x | M * |x-t| < r/2} ∩ Icc 0 T,
      by rw [inter_comm]; exact inter_mem_nhdsWithin _ small, ?_⟩
    filter_upwards [(quadratic_point a ht.1 c hc).norm.eventually_lt_const
      (by simpa using half_pos hr : ‖(0:CVec)‖ < r/2)] with L hL
    intro x hx
    have int (u : ℝ) (hu : u ∈ Icc 0 T) : IntervalIntegrable (f L) volume 0 u := by
      apply ContinuousOn.intervalIntegrable
      exact (show Continuous (fun s : ℝ => Complex.exp
        (Complex.I * (L * s^2 * c : ℝ))) by fun_prop).continuousOn.smul
          (ha.mono (uIcc_subset_Icc ⟨le_rfl,hu.1.trans hu.2⟩ hu))
    have gap : ‖F L x - F L t‖ ≤ M * |x-t| := by
      dsimp [F]
      rw [intervalIntegral.integral_interval_sub_left (int x hx.2) (int t ht)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      simp only [f, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, one_mul]
      exact hM (mem_image_of_mem _ (uIcc_subset_Icc ht hx.2 (uIoc_subset_uIcc hs)))
    rw [dist_zero_left]
    exact lt_of_le_of_lt (norm_le_norm_sub_add (F L x) (F L t))
      ((add_lt_add (gap.trans_lt hx.1) hL).trans_eq (add_halves r))
  simpa [F,f] using Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp uniform) ε he

end
end APulso
