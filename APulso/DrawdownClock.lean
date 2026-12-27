import APulso.Drawdown

/-! The integral of squared negative work controls logarithmic slope
growth. Integrate only up to an attained time, even at a finite stop. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section

theorem drawdown_cont {a : State} {t : ℝ} (live : t ∈ (flowPrefix a).attained) :
    ContinuousOn (fun s => drawdown (PeriodicIVP.flow.value a s)) (Icc 0 t) := by
  let u := PeriodicIVP.flow.value a
  let X := fun s => hilbert3 (u s)
  let V := fun s => mild (u s)
  let B := fun s => (MildState.product (V s) (V s) : Hilbert)
  have cx : ContinuousOn X (Icc 0 t) := PeriodicIVP.flow.continuous3 a t live.1 live.2
  have cv : ContinuousOn V (Icc 0 t) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr cx
  have cb : ContinuousOn B (Icc 0 t) :=
    MildState.space.subtypeL.continuous.comp_continuousOn
      (MildState.bounded_product.continuous.comp_continuousOn (cv.prodMk cv))
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn cx
  obtain ⟨C,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn cb
  have hA := (norm_nonneg _).trans (ha 0 ⟨le_rfl,live.1⟩)
  have hC := (norm_nonneg _).trans (hc 0 ⟨le_rfl,live.1⟩)
  have eq (k : Lattice) (s : ℝ) :
      length k ^ 5 * rowWork (u s) k = (inner ℂ (X s k) (B s k)).re := by
    have hm := MildState.product_modes (V s) (V s) k
    unfold V at hm
    rw [raw_mild] at hm
    change _ = (inner ℂ (weighted 3 (u s).val k)
      ((MildState.product (V s) (V s) : Hilbert) k)).re
    rw [hm]
    unfold weighted rowWork
    change _ = (inner ℂ ((↑(length k ^ 3) : ℂ) • (u s).val k)
      ((↑(length k ^ 2) : ℂ) • bilinear (u s).val (u s).val k)).re
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,← mul_assoc,←pow_add]
  unfold drawdown
  apply continuousOn_tsum (u := fun k => A*C*(1 / length k ^ 4)) _
    (LatticeBound.summable_inverse_fourth.mul_left (A*C)) _
  · intro k
    by_cases hk : k = 0
    · simp [hk,rowWork,show ∀ s, (PeriodicIVP.flow.value a s).val 0 = 0 from
        fun s => (u s).property.1.1]
      exact continuousOn_const
    have eval := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).continuous
    have cc := Complex.continuous_re.comp_continuousOn ((eval.comp_continuousOn cx).inner (𝕜 := ℂ) (eval.comp_continuousOn cb))
    have hp := zero_lt_one.trans_le (frequency_gap hk)
    have cw : ContinuousOn (fun s => rowWork (u s) k) (Icc 0 t) := by
      apply (cc.div_const (length k ^ 5)).congr
      intro s _
      symm
      change (inner ℂ (X s k) (B s k)).re / _ = _
      rw [← eq, mul_div_cancel_left₀ _ (by positivity)]
    exact cw.neg.sup continuousOn_const
  · intro k s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
    have nn : 0 ≤ A*C*(1 / length k ^ 4) := by positivity
    refine max_le ?_ nn
    by_cases hk : k = 0
    · simpa [hk,rowWork, (u s).property.1.1,u] using nn
    have hl := frequency_gap hk
    have hr : 0 < length k := zero_lt_one.trans_le hl
    have h := (Complex.re_le_norm (-(inner ℂ (X s k) (B s k)))).trans_eq (norm_neg _)
    rw [Complex.neg_re, ← eq, ← mul_neg] at h
    have h' := h.trans ((norm_inner_le_norm ..).trans
      (mul_le_mul ((lp.norm_apply_le_norm (by norm_num) _ _).trans (ha s hs))
        ((lp.norm_apply_le_norm (by norm_num) _ _).trans (hc s hs)) (norm_nonneg _) hA))
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    change -rowWork (u s) k * _ ≤ _
    by_cases hn : 0 ≤ -rowWork (u s) k
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by decide : 4 ≤ 5)) hn).trans h'
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (by positivity)).trans
        (mul_nonneg hA hC)

variable {a : State} {b t H : ℝ}

theorem drawdown_log (hb : 0 ≤ b) (bt : b ≤ t) (live : t ∈ (flowPrefix a).attained) :
    Real.log (1 + slopeSize (PeriodicIVP.flow.value a t)) -
    Real.log (1 + slopeSize (PeriodicIVP.flow.value a b)) ≤
      2 * 24920064 * ∫ s in b..t, drawdown (PeriodicIVP.flow.value a s) ^ 2 := by
  let u := PeriodicIVP.flow.value a
  let f := fun s => Real.log (1 + slopeSize (u s))
  let D := fun s => 2 * (production (u s) - loss (u s)) / (1 + slopeSize (u s))
  let g := fun s => drawdown (u s) ^ 2
  let B := fun s => f b + 2 * 24920064 * ∫ x in b..s, g x
  have sub : Icc b t ⊆ Icc 0 t := Icc_subset_Icc_left hb
  have pos (s : ℝ) : 0 < 1 + slopeSize (u s) := by unfold slopeSize; positivity
  have fc : ContinuousOn f (Icc b t) :=
    (continuousOn_const.add (((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2).mono
      sub)).log (fun s _ => (pos s).ne')
  have fd (s : ℝ) (hs : s ∈ Ico b t) : HasDerivWithinAt f (D s) (Ici s) s := by
    have l : s ∈ (flowPrefix a).attained :=
      ⟨hb.trans hs.1, fun m hm => hs.2.trans (live.2 m hm)⟩
    exact ((slope_rate a l).const_add 1).log (pos s).ne'
  have gc : ContinuousOn g (Icc b t) := ((drawdown_cont live).pow 2).mono sub
  have gi := gc.intervalIntegrable_of_Icc bt (μ := volume)
  have bc : ContinuousOn B (Icc b t) := by
    have cp := intervalIntegral.continuousOn_primitive_interval (by rw [uIcc_of_le bt]; exact gc.integrableOn_Icc : IntegrableOn g (uIcc b t) volume)
    rw [uIcc_of_le bt] at cp
    exact continuousOn_const.add (cp.const_mul _)
  have bd (s : ℝ) (hs : s ∈ Ico b t) : HasDerivWithinAt B (2*24920064*g s) (Ici s) s := by
    have c := gc.mono (Icc_subset_Icc_left hs.1)
    have ci : ContinuousWithinAt g (Ici s) s :=
      (c s ⟨le_rfl,hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
    have m := c.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc s
    rw [show 𝓝[Icc s t] s = 𝓝[≥] s from nhdsWithin_Icc_eq_nhdsGE hs.2] at m
    have i := (gc.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1
      (μ := volume)
    have mm : StronglyMeasurableAtFilter g (𝓝[>] s) volume := m.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Ici s) i mm (ci.mono Ioi_subset_Ici_self)).const_mul
      (2*24920064)).const_add (f b)
  have h := image_le_of_deriv_right_le_deriv_boundary fc fd
    (show f b ≤ B b by simp [B]) bc bd (by
      intro s _
      unfold D g
      rw [div_le_iff₀ (pos s)]
      nlinarith only [drawdown_bound (u s),sq_nonneg (drawdown (u s))])
    (show t ∈ Icc b t from ⟨bt,le_rfl⟩)
  exact sub_le_iff_le_add'.mpr h

theorem drawdown_unbounded (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (M : ℝ) :
    ∃ t ∈ Ico b H, M < ∫ s in b..t, drawdown (PeriodicIVP.flow.value a s) ^ 2 := by
  let B := Real.log (1 + slopeSize (PeriodicIVP.flow.value a b)) + 2 * 24920064 * M
  obtain ⟨N,hn,hs,hN⟩ := ((eventually_gt_atTop 0).and ((starts_late hb.2).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (16384 * Real.exp B))))).exists
  have ht := (window H hn).1.trans (window H hn).2.1
  have large := last_large stop hn (hb.1.trans hs)
  have live := ((endpoint_iff a H).mp stop).2.1
    (show start H N ∈ Ico 0 H from ⟨hb.1.trans hs,ht⟩)
  have log := drawdown_log hb.1 hs live
  refine ⟨start H N,⟨hs,ht⟩,?_⟩
  have h : B < Real.log (1 + slopeSize (PeriodicIVP.flow.value a (start H N))) := by
    rw [Real.lt_log_iff_exp_lt (by unfold slopeSize; positivity)]
    linarith
  unfold B at h
  linarith

end
end APulso.Brocot
