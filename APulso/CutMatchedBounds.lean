import APulso.CutRowRates
import APulso.CutLarge
import APulso.CutMatchedSquare

/-! A miss under the upper slope bound has finite, positive upper
limit of the scaled matched rate. A deletion can now cost a fixed
fraction of the full three-dimensional count at scale √(T-t). -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T C M r t : ℝ}

theorem matched_le_work (u g : ℝ → State) (r t : ℝ) (p : Lattice) :
    matched u g r t p ≤ |LineWork.work (u t) p| := by
  simpa only [out,Finset.sum_singleton,norm_neg,Real.norm_eq_abs] using matched_le u g r t p

theorem RowBounds.low_work (b : RowBounds u g s T C) (ht : t ∈ Ico s T)
    {R : ℝ} (rn : 0 ≤ R) (F : Finset Lattice) (low : ∀ p ∈ F, length p ≤ R) :
    (∑ p ∈ F, |LineWork.work (u t) p|) ≤ 26*C*R := by
  have sub : F ⊆ cube ⌊R⌋₊ := fun p hp =>
    (mem_cube p _).mpr (Nat.le_floor ((radius_le p).trans (low p hp)))
  have inv : ∑ p ∈ F, (length p)⁻¹ ^ 2 ≤ 26 * R :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
      ((Brocot.low_sum _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le rn) (by norm_num)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right inv b.pos.le).trans_eq (by ring))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases z : p = 0
  · rw [z,show LineWork.work (u t) 0 = 0 by simp [LineWork.work,(u t).property.1.1],abs_zero]
    exact mul_nonneg (sq_nonneg _) b.pos.le
  rw [inv_pow,le_inv_mul_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le (frequency_gap z)))]
  exact b.work t ht p

private theorem high_scaled (v : State) (F : Finset Lattice) {ρ : ℝ}
    (pos : 0 < ρ) (upper : ρ * Brocot.slopeSize v ≤ M)
    (high : ∀ p ∈ F, 1/ρ ≤ length p) :
    ρ * (∑ p ∈ F, |LineWork.work v p|) ≤ Real.sqrt 1248 * M * Real.sqrt M := by
  have le := high_work_le v F (by positivity) high pos upper
  rw [one_div,Real.sqrt_inv,div_inv_eq_mul] at le
  refine (mul_le_mul_of_nonneg_left le pos.le).trans_eq ?_
  have sq := Real.sqrt_pos.mpr pos
  field_simp

/-- A uniform bound for the full scaled matched rate. The starting
date does not enter this upper bound. -/
theorem matched_upper_of_slope (run : Run u g s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Ico s T, ∀ r,
      Real.sqrt (T-t) * matchedRate u g r t ≤ B := by
  obtain ⟨C,b⟩ := row_rates_of_slope run upper
  obtain ⟨A,ap,all⟩ := scaled_slope_bound run upper
  have cp := b.pos
  refine ⟨26*C + Real.sqrt 1248 * A * Real.sqrt A,by positivity,fun t ht r => ?_⟩
  let ρ := Real.sqrt (T-t)
  have pos : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  apply (le_div_iff₀' pos).mp
  apply Real.tsum_le_of_sum_le (matched_nn u g r t)
  intro F
  apply (Finset.sum_le_sum fun p (_ : p ∈ F) => matched_le_work u g r t p).trans
  rw [le_div_iff₀' pos, ← Finset.sum_filter_add_sum_filter_not F (fun p => length p ≤ 1/ρ),mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (b.low_work ht (by positivity : 0 ≤ 1/ρ) _
      (fun _ hp => (Finset.mem_filter.mp hp).2)) pos.le).trans_eq ?_
    field_simp
  · exact high_scaled (u t) _ pos (all t ht) fun p hp =>
      (lt_of_not_ge (Finset.mem_filter.mp hp).2).le

/-- On a miss, the scaled upper limit is then strictly positive and finite. -/
theorem matched_limsup_bounds (run : Run u g s T) (hr : r ∈ Ico s T)
    (miss : ¬ Joins u g s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M) :
    let R := limsup (fun t => ((Real.sqrt (T-t) * matchedRate u g r t : ℝ) : EReal)) (𝓝[<] T)
    (matchedThreshold : EReal) ≤ R ∧ R < ⊤ := by
  obtain ⟨B,_,all⟩ := matched_upper_of_slope run upper
  refine ⟨le_of_not_gt (mt (matched_limsup_criterion run hr).mpr miss),
    lt_of_le_of_lt (limsup_le_of_le (h := ?_)) (lt_top_iff_ne_top.mpr (EReal.coe_ne_top B))⟩
  filter_upwards [Ico_mem_nhdsLT run.lt] with t ht using EReal.coe_le_coe_iff.mpr (all t ht r)

/-- At a single date keep the low rows together and bound each
remaining row by the inverse squared cutoff. -/
theorem RowBounds.erase (b : RowBounds u g s T C) (ht : t ∈ Ico s T)
    (r : ℝ) (F : Finset Lattice) {ρ η : ℝ} (pos : 0 < ρ) (small : 0 < η) :
    ρ * (∑ p ∈ F, matched u g r t p) ≤ 26*C*η + C/η^2 * (F.card * ρ^3) := by
  have high (p) (hp : ¬ length p ≤ η/ρ) :
      |LineWork.work (u t) p| ≤ C/(η/ρ)^2 := by
    rw [le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_of_not_ge hp) 2) (abs_nonneg _)).trans (b.work t ht p)
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun p (_ : p ∈ F) => matched_le_work u g r t p) pos.le)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun p => length p ≤ η/ρ)]
  have few : (∑ p ∈ F with ¬ length p ≤ η/ρ, |LineWork.work (u t) p|) ≤
      F.card * (C/(η/ρ)^2) := by
    refine (Finset.sum_le_sum (fun p hp => high p (Finset.mem_filter.mp hp).2)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le ..))
      (div_nonneg b.pos.le (sq_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (b.low_work ht (by positivity : 0 ≤ η/ρ) _ (fun _ hp => (Finset.mem_filter.mp hp).2))
      few) pos.le) (le_of_eq ?_)
  field_simp

/-- The erasure allowance is chosen once. The set can then depend
on the date, the start and all the readings. -/
theorem small_deletions (run : Run u g s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico s T, ∀ r, ∀ H : Finset Lattice,
      H.card * Real.sqrt (T-t)^3 ≤ δ →
      Real.sqrt (T-t) * (∑ p ∈ H, matched u g r t p) ≤ ε := by
  obtain ⟨C,b⟩ := row_rates_of_slope run upper
  have cp := b.pos
  let η := ε / (52*C)
  have hp : 0 < η := by unfold η; positivity
  refine ⟨ε*η^2/(2*C),by positivity,fun t ht r H budget => ?_⟩
  have pos := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  refine (b.erase ht r H pos hp).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ C/η^2))).trans_eq ?_)
  rw [show 26*C*η = ε/2 by unfold η; field_simp; ring]
  field_simp
  ring

/-- A fixed positive fraction of the cubic count can be removed from
one late list without taking the scaled sum below half the threshold. -/
theorem missed_cubic_deletions (run : Run u g s T) (miss : ¬ Joins u g s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ico s T, ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧
      ∃ F : Finset Lattice, ∀ H : Finset Lattice, H.card * Real.sqrt (T-t)^3 ≤ δ →
        matchedThreshold/2 ≤ Real.sqrt (T-t) * ∑ p ∈ F \ H, matched u g r t p := by
  obtain ⟨δ,pos,small⟩ := small_deletions run upper (half_pos matchedThreshold_pos)
  refine ⟨δ,pos,fun r hr => (matched_bound_of_slope run (by norm_num)
    (missed_slope_bound run miss) hr 0).mono ?_⟩
  rintro t ⟨rt,lt,F,all⟩
  have big := all ∅ (by simp)
  rw [Finset.sdiff_empty,show (1:ℝ)/8192/32000 = matchedThreshold by
    rw [matchedThreshold_eq]; norm_num] at big
  refine ⟨rt,lt,F,fun H budget => ?_⟩
  have bound := small t ⟨hr.1.trans rt.le,lt⟩ r H budget
  have extra := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right
    (s₁ := F) (s₂ := H)) (fun p _ _ => matched_nn u g r t p)
  rw [← Finset.sum_inter_add_sum_sdiff F H,mul_add] at big
  linarith only [big,bound,mul_le_mul_of_nonneg_left extra (Real.sqrt_nonneg (T-t))]

/-- Under the upper slope bound the first power is integrable,
even if a miss forces the integral of the square to diverge. -/
theorem matched_integrable_of_slope (run : Run u g s T) (hr : r ∈ Ico s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M) :
    IntervalIntegrable (matchedRate u g r) volume r T := by
  obtain ⟨B,_,bound⟩ := matched_upper_of_slope run upper
  have hf : IntervalIntegrable (fun q => B*(T-q)^(-(1/2:ℝ))) volume r T := by
    simpa only [sub_sub_cancel,sub_zero] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := T-r) (b := 0)
        (by norm_num : -1 < -(1/2:ℝ))).comp_sub_left T).const_mul B
  have meas := matchedRate_measurable run hr
  rw [← restrict_Ioo_eq_restrict_Ioc] at meas
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.2.le] at hf ⊢
  refine Integrable.mono' hf meas ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq
  have pos := sub_pos.mpr hq.2
  rw [Real.norm_of_nonneg (show 0 ≤ matchedRate u g r q from tsum_nonneg (matched_nn u g r q)),
    Real.rpow_neg pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr pos)).mpr (bound q ⟨hr.1.trans hq.1.le,hq.2⟩ r)

/-- The same upper slope bound caps the contribution of any one
quarter-left interval, independently of its date and list. -/
theorem matched_square_block_cap (run : Run u g s T) (hr : r ∈ Ico s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M) :
    ∃ D : ℝ, ∀ t ∈ Ioo r T, ∀ F : Finset Lattice,
      (∫ q in t..quarterLeft T t, (∑ p ∈ F, matched u g r q p)^2) ≤ D := by
  obtain ⟨B,bp,bound⟩ := matched_upper_of_slope run upper
  refine ⟨(2*B)^2,fun t ht F => ?_⟩
  obtain ⟨tb,bt⟩ := quarterLeft_dates ht.2
  have pos := sub_pos.mpr ht.2
  have rp := Real.sqrt_pos.mpr pos
  refine le_trans (intervalIntegral.integral_mono_on tb.le
    (matched_sum_sq_integrable run hr ht.1.le tb.le bt F)
    (intervalIntegrable_const (c := (2*B/Real.sqrt (T-t))^2)) ?_) ?_
  · intro q hq
    have half := Real.sqrt_le_sqrt (sub_le_sub_left hq.2 T)
    rw [quarterLeft,sub_sub_cancel,Real.sqrt_div pos.le,show Real.sqrt 4 = 2 by norm_num] at half
    have nn : 0 ≤ ∑ p ∈ F, matched u g r q p := Finset.sum_nonneg fun _ _ => matched_nn ..
    apply pow_le_pow_left₀ nn
    rw [le_div_iff₀' rp]
    have sq : q ∈ Ico s T := ⟨hr.1.trans (ht.1.le.trans hq.1),hq.2.trans_lt bt⟩
    have le := (mul_le_mul_of_nonneg_left ((matched_summable u g r q).sum_le_tsum F
      (fun _ _ => matched_nn ..)) (Real.sqrt_nonneg (T-q))).trans (bound q sq r)
    linarith only [le,mul_le_mul_of_nonneg_right half nn]
  · rw [intervalIntegral.integral_const,smul_eq_mul,div_pow,Real.sq_sqrt pos.le]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub bt.le le_rfl) (by positivity)).trans_eq
      (mul_div_cancel₀ _ pos.ne')

end
end APulso.CutFlow
