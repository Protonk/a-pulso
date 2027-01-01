import APulso.CompanyOutputs
import APulso.CompanyScale
import APulso.CompanyPassage
import APulso.CompanyTest

/-! On pairs of dates with little giving by the common rows, the
trimmed sum is bounded by the slope at the first date. Integrate over
both dates and use the clock on the earlier interval. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory Real
noncomputable section

variable {J F : Finset Lattice} {P Q R : Lattice → ℝ → ℝ} {U : Lattice → ℝ}
    {u g : ℝ → State} {r s a t b T σ L C N Z D M K α l m c : ℝ}

/-- Every nonzero summand survives restriction to the rows active in
both original columns. The later reading can be bounded there. -/
private theorem active_giving {A G : Lattice → ℝ → ℝ} {v W : Lattice → ℝ}
    {w : ℝ → ℝ} {B : ℝ}
    (h : CompanyRates J F A G P Q U v W w a t b σ L C N Z D B M)
    (z : ℝ × ℝ) :
    ∃ E ⊆ J, rectSum J P Q v z.1 z.2 = rectSum E P Q v z.1 z.2 ∧
      (∑ i ∈ E, Q i z.2) ≤ ∑ i ∈ company F A G z, G i z.2 := by
  let E := J ∩ company F A G z
  have sub : E ⊆ J := Finset.inter_subset_left
  refine ⟨E,sub,?_,?_⟩
  · refine (Finset.sum_subset sub ?_).symm
    intro i hi outside
    rcases (h.pn i hi z.1).eq_or_lt with eq|left
    · rw [rectRow,← eq,zero_mul,zero_div]
    rcases (h.qn i hi z.2).eq_or_lt with eq|right
    · rw [rectRow,← eq,mul_zero,zero_div]
    have wp := zero_lt_one.trans_le (h.weight z.1)
    have first := (mul_pos_iff_of_pos_left wp).mp (left.trans_le (h.pl i hi z.1))
    exact False.elim (outside (Finset.mem_inter.mpr
      ⟨hi,Finset.mem_filter.mpr ⟨h.sub hi,first,right.trans_le (h.ql i hi z.2)⟩⟩))
  exact (Finset.sum_le_sum fun i hi => h.ql i (sub hi) z.2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ hi _ => (Finset.mem_filter.mp hi).2.2.le)

variable (h : CompanyRates J F (protectedEarly u g r a t σ L R l)
    (protectedRate R l (upperStrip u g r t σ)) P Q U (fun p => ‖(u t).val p‖^2)
    (loss u t b) (receiptWeight u a t L) a t b σ L C N Z D
    ((512*C/σ)*(b-t)*L^2*N^3/Z) M)
  (run : Run u g s T) (hr : r ∈ Ico s T) (cost : BandError u s T R) (lp : 0 < l)
  (band : GuardedBand u g r a t b T σ L C K α N Z D R l F)
  (large : max (512*C/σ) 128000 ≤ m)
  (scale : 216^3 * (m*(b-t)*L^2*N^3/Z)^2 * (m*(D/Z)*N^3) * (c/(√L*√(b-t)))^4 *
    ((b-t)*C*L*√(t-a))^6 ≤ Z*(Z/m)^6)

include h cost lp band large scale in
private theorem giving_pointwise (z : ℝ × ℝ)
    (small : (∑ i ∈ company F (protectedEarly u g r a t σ L R l)
      (protectedRate R l (upperStrip u g r t σ)) z,
        protectedRate R l (upperStrip u g r t σ) i z.2) ≤ c/(√L*√(b-t))) :
    ((b-t)*C*L*√(t-a)) * rectSum J P Q (fun p => ‖(u t).val p‖^2) z.1 z.2 ≤
      (Z/m)*Brocot.slopeSize (u z.1) := by
  obtain ⟨E,sub,eq,due⟩ := active_giving h z
  obtain ⟨ma,mb⟩ := max_le_iff.mp large
  have mp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 128000) mb
  have zp := band.zp
  have np := zero_lt_one.trans_le band.np
  have lo := zero_lt_one.trans_le band.cap.scale
  have hp := sub_pos.mpr band.late
  have dp := band.dp
  have bill (i : Lattice) (hi : i ∈ E) :
      P i z.1 ^ 2 ≤ 4*‖(u t).val i‖^2*‖bilinear (u z.1).val (u z.1).val i‖^2 := by
    have cap := h.pl i (sub hi) z.1
    have wp := zero_lt_one.trans_le (h.weight z.1)
    rw [protectedEarly,mul_div_cancel₀ _ wp.ne'] at cap
    have low := cap.trans (protectedRate_le cost lp (lowerStrip_nn ..))
    refine (pow_le_pow_left₀ (h.pn i (sub hi) _) low 2).trans ?_
    simpa only [mul_assoc,mul_left_comm] using lowerStrip_work u g r t z.1 band.small i
  have paid := company_pointwise (u z.1) E (fun i => P i z.1) (fun i => Q i z.2)
    (fun i => ‖(u t).val i‖^2) (by positivity : 0 ≤ m*(b-t)*L^2*N^3/Z) zp
    (by positivity : 0 ≤ m*(D/Z)*N^3) (fun i hi => h.vp i (sub hi))
    (fun i hi => h.qn i (sub hi) z.2)
    (fun i hi => (h.cap i (sub hi) z.2).trans (by gcongr)) bill
    (fun i hi => (h.floor i (sub hi)).trans (by gcongr)) (due.trans small)
  rw [eq]
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0)
    (mul_nonneg (div_nonneg zp.le mp.le) (sq_nonneg _))
  rw [mul_pow ((b-t)*C*L*√(t-a)),mul_pow (Z/m)]
  apply le_of_mul_le_mul_left _ zp
  rw [mul_left_comm Z]
  refine (mul_le_mul_of_nonneg_left paid (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right scale
    (by positivity : 0 ≤ Brocot.slopeSize (u z.1)^6)).trans_eq (mul_assoc ..))

include h run hr cost lp band large scale in
/-- On any region of small common giving, the trimmed integral costs
at most Z/m. The region may depend on both observation dates. -/
theorem CompanyRates.small_giving_slope {Ω : Set (ℝ × ℝ)}
    (ho : NullMeasurableSet Ω (companyMeasure a t b))
    (small : ∀ z ∈ Ω, (∑ i ∈ company F (protectedEarly u g r a t σ L R l)
      (protectedRate R l (upperStrip u g r t σ)) z,
        protectedRate R l (upperStrip u g r t σ) i z.2) ≤ c/(√L*√(b-t))) :
    (∫ z, Ω.indicator (fun z => rectSum J P Q (fun p => ‖(u t).val p‖^2) z.1 z.2) z
      ∂companyMeasure a t b) ≤ Z/m := by
  have mp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 128000) ((le_max_right ..).trans large)
  have free := div_nonneg band.zp.le mp.le
  let A := (b-t)*C*L*√(t-a)
  have ap : 0 < A := mul_pos (mul_pos (mul_pos (sub_pos.mpr band.late)
    (zero_lt_one.trans_le band.cap.one)) (zero_lt_one.trans_le band.cap.scale))
      (sqrt_pos.mpr (sub_pos.mpr band.early))
  let Y (x : ℝ) := Brocot.slopeSize (u x)
  have slope : Integrable Y (volume.restrict (Ioo a t)) := by
    have sa := hr.1.trans band.ra
    have arc := (run.arc t ⟨sa.trans band.early.le,band.late.trans band.attained⟩).restrict sa le_rfl
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le band.early.le).mp
      (arc.slope_cont.intervalIntegrable_of_Icc band.early.le)
  have full : Integrable (fun z => Y z.1) (companyMeasure a t b) :=
    slope.comp_fst (volume.restrict (Ioo t b))
  have total : (∫ z, Y z.1 ∂companyMeasure a t b) ≤ A := by
    have diss := band.cap.diss a t band.ra band.early band.late.le
    rw [intervalIntegral.integral_of_le band.early.le,integral_Ioc_eq_integral_Ioo] at diss
    rw [companyMeasure,integral_fun_fst Y,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
      Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr band.late.le)]
    exact (mul_le_mul_of_nonneg_left diss (sub_nonneg.mpr band.late.le)).trans_eq (by unfold A; ring)
  have cap := integral_mono ((h.payment.1.indicator₀ ho).const_mul A)
    (full.const_mul (Z/m)) (fun z => by
      by_cases mem : z ∈ Ω
      · rw [indicator_of_mem mem]
        exact giving_pointwise h cost lp band large scale z (small z mem)
      rw [indicator_of_notMem mem,mul_zero]
      exact mul_nonneg free (sq_nonneg _))
  rw [integral_const_mul,integral_const_mul] at cap
  apply le_of_mul_le_mul_left _ ap
  exact cap.trans ((mul_le_mul_of_nonneg_left total free).trans_eq (mul_comm ..))

end
end APulso.CutFlow
