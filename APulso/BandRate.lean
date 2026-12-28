import APulso.BandWindow

/-! Compare a late gain in the band with an arbitrary integrable rate.
All comparisons take place strictly inside the lifetime. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter Topology MeasureTheory
noncomputable section

variable {a : State} {b t H : ℝ} {N : ℕ} {f : ℝ → ℝ}

theorem band_witness (hb : 0 ≤ b) (bt : b ≤ t) (live : t ∈ (flowPrefix a).attained)
    (A : ℝ) (hf : IntervalIntegrable f volume b t)
    (rise : bandSlope N (PeriodicIVP.flow.value a b) < bandSlope N (PeriodicIVP.flow.value a t))
    (less : A * (energy (PeriodicIVP.flow.value a b) - energy (PeriodicIVP.flow.value a t)) +
        2 * (∫ s in b..t, f s) <
      bandSlope N (PeriodicIVP.flow.value a t) - bandSlope N (PeriodicIVP.flow.value a b)) :
    ∃ s ∈ Icc b t, let u := PeriodicIVP.flow.value a s
                   A * slopeSize u + f s < bandGain N u := by
  let u := PeriodicIVP.flow.value a
  let Y := fun s => slopeSize (u s)
  have yi : IntervalIntegrable Y volume b t :=
    (((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2).mono
      (Icc_subset_Icc_left hb)).intervalIntegrable_of_Icc bt
  have bal : (∫ s in b..t, 2 * bandGain N (u s)) = bandSlope N (u t) - bandSlope N (u b) :=
    meter_balance (bandWeight_bounds N) a hb bt live.2
  have bi : IntervalIntegrable (fun s => 2 * bandGain N (u s)) volume b t := by
    by_contra h
    rw [intervalIntegral.integral_undef h] at bal
    exact (sub_pos.mpr rise).ne bal
  by_contra! h
  have le := intervalIntegral.integral_mono_on bt bi (((yi.const_mul A).add hf).const_mul 2)
    (fun s hs => mul_le_mul_of_nonneg_left (le_of_not_gt (h s hs)) (by norm_num))
  rw [bal,intervalIntegral.integral_const_mul,intervalIntegral.integral_add (yi.const_mul A) hf,
    intervalIntegral.integral_const_mul] at le
  have e : energy (u t) + 2 * (∫ s in b..t, Y s) = energy (u b) :=
    FlowEnergy.balance a hb bt live.2
  unfold u at e le
  linarith only [le,less,congrArg (A * ·) e]

private theorem late_integral (bh : b < H) (hf : IntegrableOn f (Ico b H))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ N in atTop, ∀ r ∈ Ico (opening H N) H, ∀ t ∈ Ico r H,
      IntervalIntegrable f volume r t ∧ (∫ s in r..t, f s) < ε := by
  have h : IntegrableOn f (Icc b H) := (integrableOn_Icc_iff_integrableOn_Ico).mpr hf
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (show IntegrableOn f (uIcc b H) from by rwa [uIcc_of_le bh.le])
  rw [uIcc_of_le bh.le] at hc
  obtain ⟨δ,d,near⟩ := Metric.continuousWithinAt_iff.mp (hc H (right_mem_Icc.mpr bh.le))
    (ε/2) (by positivity)
  filter_upwards [opening_late bh, opening_late (show H - δ/2 < H by linarith)] with n hn hd
  have small (s) (hs : s ∈ Ico (opening H n) H) :
      |(∫ z in b..s, f z) - (∫ z in b..H, f z)| < ε/2 := by
    rw [← Real.dist_eq]
    apply near ⟨hn.trans hs.1,hs.2.le⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hs.1,hs.2,hd,d]
  intro r hr t ht
  have br := hn.trans hr.1
  have ri := (intervalIntegrable_iff_integrableOn_Icc_of_le br).mpr
    (h.mono_set (Icc_subset_Icc_right hr.2.le))
  have ti := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (h.mono_set (Icc_subset_Icc br ht.2.le))
  refine ⟨ti,?_⟩
  linarith only [intervalIntegral.integral_add_adjacent_intervals ri ti,
    (abs_lt.mp (small r hr)).1,(abs_lt.mp (small t ⟨hr.1.trans ht.1,ht.2⟩)).2]

/-- The witness may depend on the proposed rate f. -/
theorem late_band (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (hf : IntegrableOn f (Ico b H)) {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b ≤ s ∧
        let u := PeriodicIVP.flow.value a s
        (N:ℝ)/131072 ≤ slopeSize u ∧ slopeSize u < (N:ℝ)/16384 ∧
          A * N * slopeSize u + N * f s < bandGain N u := by
  obtain ⟨hp,past,_⟩ := (endpoint_iff a H).mp stop
  filter_upwards [eventually_ge_atTop 4, opening_late hb.2, band_crossing stop,
    little_left past hp (show 0 < 1/262144/A by positivity),
    late_integral hb.2 hf (show (0:ℝ) < 1/524288 by norm_num)] with n hn h0 crossing p small
  have pn : 0 < n := by omega
  have npos : 0 < (n:ℝ) := by positivity
  obtain ⟨r,t,hr,rt,ht,low,high,bounds⟩ := crossing
  have r0 := hb.1.trans (h0.trans hr)
  have th := ht.trans (span H hn).2.1
  have live := past (show t ∈ Ico 0 H from ⟨r0.trans rt,th⟩)
  have rh : r ∈ Ico (opening H n) H := ⟨hr,rt.trans_lt th⟩
  have save := (lt_div_iff₀ ha).mp (p r rh t ⟨rt,th⟩)
  obtain ⟨hi,cap⟩ := small r rh t ⟨rt,th⟩
  have drop := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show energy (PeriodicIVP.flow.value a r) - energy (PeriodicIVP.flow.value a t) ≤
      2*(t-r) + energy (PeriodicIVP.flow.value a r) - energy (PeriodicIVP.flow.value a t)
      by linarith only [rt]) ha.le) save
  obtain ⟨s,hs,gain⟩ := band_witness (N := n) r0 rt live (A*n) (hi.const_mul (n:ℝ))
    (by linarith only [low,high,npos]) (by
      rw [intervalIntegral.integral_const_mul]
      linarith only [low,high,mul_lt_mul_of_pos_left cap npos,
        mul_lt_mul_of_pos_left drop npos])
  exact ⟨s,⟨hr.trans hs.1,hs.2.trans_lt ht⟩,past ⟨r0.trans hs.1,hs.2.trans_lt th⟩,
    h0.trans (hr.trans hs.1),(bounds s hs).1,(bounds s hs).2,gain⟩

end
end APulso.Brocot
