import APulso.CompanyCredit
import APulso.CompanySmall

/-! Compare the trimmed integral with the weighted square on a region
of pairs of dates. Nothing requires the region to be a product. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {J F : Finset Lattice} {A G P Q : Lattice → ℝ → ℝ} {U v W : Lattice → ℝ}
    {w : ℝ → ℝ} {a t b σ L C N Z D B M : ℝ} {Ω : Set (ℝ × ℝ)}

namespace CompanyRates

variable (h : CompanyRates J F A G P Q U v W w a t b σ L C N Z D B M)
include h

theorem payment :
    Integrable (fun z => rectSum J P Q v z.1 z.2) (companyMeasure a t b) ∧
    σ^2/320*Z ≤ ∫ z, rectSum J P Q v z.1 z.2 ∂companyMeasure a t b := by
  obtain ⟨int,eq⟩ := company_product h.early.ordered h.late.ordered h.pi h.qi v
  refine ⟨int,?_⟩
  rw [eq]
  refine le_trans (b := σ^2/40*(Z/8)) (by exact le_of_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_left h.mass (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [h.left p hp,h.right p hp]
  have := h.vp p hp
  field_simp
  ring

theorem payment_nn (z : ℝ × ℝ) : 0 ≤ rectSum J P Q v z.1 z.2 :=
  Finset.sum_nonneg fun p hp =>
    div_nonneg (mul_nonneg (h.pn p hp z.1) (h.qn p hp z.2)) (h.vp p hp).le

theorem payment_le (mp : 0 < M) {z : ℝ × ℝ} (hx : z.1 ∈ Ioo a t) (hy : z.2 ∈ Ioo t b) :
    rectSum J P Q v z.1 z.2 ≤ M*w z.1 * rectSum F A G U z.1 z.2 := by
  have wp := zero_lt_one.trans_le (h.weight z.1)
  have pos (i) (hi : i ∈ F) : 0 ≤ rectRow A G U i z.1 z.2 :=
    div_nonneg (mul_nonneg (h.early.nonneg i hi _ hx) (h.late.nonneg i hi _ hy)) (h.up i hi).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg h.sub
    (fun i hi _ => pos i hi)) (mul_pos mp wp).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have up := h.up i (h.sub hi)
  have vp := h.vp i hi
  have cmp := mul_le_mul (h.pl i hi z.1) (h.ql i hi z.2) (h.qn i hi z.2)
    ((h.pn i hi z.1).trans (h.pl i hi z.1))
  rw [rectRow,rectRow,← mul_div_assoc,div_le_div_iff₀ vp up]
  exact (mul_le_mul cmp (h.norm i hi) up.le
    ((mul_nonneg (h.pn i hi z.1) (h.qn i hi z.2)).trans cmp)).trans_eq (by ring)

theorem test (mp : 0 < M) (cp : 0 < C) (at' : a < t) (tb : t < b)
    (ho : NullMeasurableSet Ω (companyMeasure a t b)) :
    (∫ z, Ω.indicator (fun z => rectSum J P Q v z.1 z.2) z ∂companyMeasure a t b)^2 ≤
      (∫ z, Ω.indicator (fun z => (rectSum F A G U z.1 z.2)^2) z ∂companyMeasure a t b) *
        (M^2*((b-t)*((1+C)*(t-a)))) := by
  let μ := companyMeasure a t b
  let f (z : ℝ × ℝ) := rectSum J P Q v z.1 z.2
  let g (z : ℝ × ℝ) := (rectSum F A G U z.1 z.2)^2
  let m := ∫ z, Ω.indicator f z ∂μ
  let d := M^2*((b-t)*((1+C)*(t-a)))
  have dp : 0 < d := by
    have := sub_pos.mpr at'
    have := sub_pos.mpr tb
    unfold d
    positivity
  have gi : Integrable g μ := company_square_integrable h.early h.late
  have wi := h.wi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le at'.le,IntegrableOn] at wi
  have fi := h.payment.1.indicator₀ ho
  have mm : 0 ≤ m := integral_nonneg (indicator_nonneg fun z _ => h.payment_nn z)
  let x := m/d
  have xn : 0 ≤ x := div_nonneg mm dp.le
  have fee := (wi.comp_fst (volume.restrict (Ioo t b))).const_mul (x^2*M^2)
  have le := integral_mono_ae (fi.const_mul (2*x)) ((gi.indicator₀ ho).add fee) (by
    rw [companyMeasure,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    simp only [Pi.add_apply,g]
    by_cases inside : z ∈ Ω
    · rw [indicator_of_mem inside,indicator_of_mem inside]
      linarith only [mul_le_mul_of_nonneg_left (h.payment_le (z := z) mp hz.1 hz.2)
        (by positivity : 0 ≤ 2*x),sq_nonneg (rectSum F A G U z.1 z.2 - x*M*w z.1)]
    · rw [indicator_of_notMem inside,indicator_of_notMem inside,mul_zero]
      positivity)
  simp only [Pi.add_apply] at le
  rw [integral_const_mul,integral_add (gi.indicator₀ ho) fee,integral_const_mul] at le
  simp only [μ,companyMeasure] at le
  rw [integral_fun_fst (fun z => w z ^ 2),smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr tb.le)] at le
  have wc := h.wc
  rw [intervalIntegral.integral_of_le at'.le,integral_Ioc_eq_integral_Ioo] at wc
  have bound : 2*x*m ≤ (∫ z, Ω.indicator g z ∂μ) + x^2*d := by
    refine le.trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wc (sub_nonneg.mpr tb.le))
      (by positivity : 0 ≤ x^2*M^2)).trans_eq (by unfold d; ring)
  have xd : x*d = m := div_mul_cancel₀ _ dp.ne'
  change m^2 ≤ _ * d
  have key := mul_le_mul_of_nonneg_right bound dp.le
  rw [show 2*x*m*d = 2*(x*d)*m by ring,add_mul,
    show x^2*d*d = (x*d)^2 by ring,xd] at key
  change m^2 ≤ (∫ z, Ω.indicator g z ∂μ) * d
  linarith only [key]

end CompanyRates

end
end APulso.CutFlow
