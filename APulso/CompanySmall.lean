import APulso.CompanyRates

/-! Bound the integral of the common rates over any region of date
pairs where either reading is small on the names active together.
The region need not be a product of two sets of dates. -/

namespace APulso.CutFlow
open Toromi.Sobolev Set MeasureTheory
noncomputable section

variable {J F : Finset Lattice} {A G P Q : Lattice → ℝ → ℝ} {U v W : Lattice → ℝ}
  {w : ℝ → ℝ} {a t b σ L C N Z D B M X Y : ℝ} {Ω : Set (ℝ × ℝ)}

/-- A separated sum can be integrated on the product before imposing
any condition on the two dates. -/
theorem company_product (at' : a ≤ t) (tb : t ≤ b)
    (ip : ∀ i ∈ J, IntervalIntegrable (P i) volume a t)
    (iq : ∀ i ∈ J, IntervalIntegrable (Q i) volume t b) (v : Lattice → ℝ) :
    Integrable (fun z => rectSum J P Q v z.1 z.2) (companyMeasure a t b) ∧
    (∫ z, rectSum J P Q v z.1 z.2 ∂companyMeasure a t b) =
      ∑ i ∈ J, (∫ x in a..t, P i x) * (∫ y in t..b, Q i y) / v i := by
  have each (i) (hi : i ∈ J) :
      Integrable (fun z => rectRow P Q v i z.1 z.2) (companyMeasure a t b) := by
    have left := (intervalIntegrable_iff_integrableOn_Ioo_of_le at').mp (ip i hi)
    have right := (intervalIntegrable_iff_integrableOn_Ioo_of_le tb).mp (iq i hi)
    exact ((show Integrable _ _ from left).mul_prod right).div_const _
  refine ⟨integrable_finsetSum J each,?_⟩
  simp only [rectSum]
  rw [integral_finsetSum J each]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [companyMeasure]
  simp only [rectRow,integral_div,integral_prod_mul (P i) (Q i),
    intervalIntegral.integral_of_le at',intervalIntegral.integral_of_le tb,
    integral_Ioc_eq_integral_Ioo]

private theorem first_column (at' : a ≤ t) (tb : t ≤ b)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume a t) :
    Integrable (fun z => f z.1) (companyMeasure a t b) ∧
    (∫ z, f z.1 ∂companyMeasure a t b) = (∫ x in a..t, f x) * (b-t) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le at',IntegrableOn] at hi
  refine ⟨hi.comp_fst (volume.restrict (Ioo t b)),?_⟩
  rw [companyMeasure,integral_fun_fst f,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr tb),intervalIntegral.integral_of_le at',
    integral_Ioc_eq_integral_Ioo,mul_comm]

/-- Integral Cauchy with an upper bound on the first factor.
Using the bound avoids division by a possibly zero second factor. -/
private theorem company_cauchy {K g H : ℝ × ℝ → ℝ} {R : ℝ}
    (iK : Integrable K (companyMeasure a t b))
    (ig : Integrable g (companyMeasure a t b))
    (iH : Integrable H (companyMeasure a t b))
    (hm : NullMeasurableSet Ω (companyMeasure a t b))
    (gn : ∀ z, 0 ≤ g z) (hn : ∀ z, 0 ≤ H z)
    (xn : 0 ≤ X) (rp : 0 < R) (cap : (∫ z, g z ∂companyMeasure a t b) ≤ R)
    (small : ∀ z ∈ Ω, K z ^ 2 ≤ X * g z * H z) :
    (∫ z, Ω.indicator K z ∂companyMeasure a t b)^2 ≤
      X * R * (∫ z, H z ∂companyMeasure a t b) := by
  let I := ∫ z, Ω.indicator K z ∂companyMeasure a t b
  have point (z) : (2*(I*R))*Ω.indicator K z ≤ I^2*g z + (R^2*X)*H z := by
    have sq : (Ω.indicator K z)^2 ≤ X * g z * H z := by
      by_cases hz : z ∈ Ω
      · rw [indicator_of_mem hz]
        exact small z hz
      rw [indicator_of_notMem hz,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (mul_nonneg xn (gn z)) (hn z)
    rw [mul_assoc 2]
    refine two_mul_le_add_of_sq_le_mul (mul_nonneg (sq_nonneg _) (gn z))
      (mul_nonneg (mul_nonneg (sq_nonneg _) xn) (hn z)) ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left sq (sq_nonneg _)).trans_eq (by ring)
  have pay := integral_mono ((iK.indicator₀ hm).const_mul (2*(I*R)))
    ((ig.const_mul (I^2)).add (iH.const_mul (R^2*X))) point
  simp only [Pi.add_apply] at pay
  rw [integral_add (ig.const_mul _) (iH.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at pay
  apply le_of_mul_le_mul_left _ rp
  unfold I at *
  linarith only [pay,mul_le_mul_of_nonneg_left cap
    (sq_nonneg (∫ z, Ω.indicator K z ∂companyMeasure a t b))]

/-- Restrict the sum to names passing both tests before charging
the chosen reading. Only the second factor uses all of J. -/
private theorem CompanyRates.common_square
    (h : CompanyRates J F A G P Q U v W w a t b σ L C N Z D B M)
    (z : ℝ × ℝ) (f H : Lattice → ℝ) {r : ℝ} (rn : 0 ≤ r)
    (fn : ∀ i ∈ company F A G z, 0 ≤ f i) (hn : ∀ i ∈ J, 0 ≤ H i)
    (xn : 0 ≤ X) (low : (∑ i ∈ company F A G z, f i) ≤ X)
    (cost : ∀ i ∈ J, rectRow P Q v i z.1 z.2 ^ 2 ≤ f i * (r * H i)) :
    rectSum J P Q v z.1 z.2 ^ 2 ≤ X * r * ∑ i ∈ J, H i := by
  let S := J.filter fun i => i ∈ company F A G z
  have sj : S ⊆ J := Finset.filter_subset _ _
  have sc : S ⊆ company F A G z := fun _ hi => (Finset.mem_filter.mp hi).2
  have eq : (∑ i ∈ S, rectRow P Q v i z.1 z.2) = rectSum J P Q v z.1 z.2 := by
    refine Finset.sum_filter_of_ne fun i hi ne => ?_
    have pp := (h.pn i hi z.1).lt_of_ne (fun e => ne (by simp [rectRow,← e]))
    have qp := (h.qn i hi z.2).lt_of_ne (fun e => ne (by simp [rectRow,← e]))
    exact Finset.mem_filter.mpr ⟨h.sub hi,pos_of_mul_pos_right
      (pp.trans_le (h.pl i hi z.1)) (zero_le_one.trans (h.weight z.1)),
      qp.trans_le (h.ql i hi z.2)⟩
  have cap := (Finset.sum_le_sum_of_subset_of_nonneg sc
    (fun i hi _ => fn i hi)).trans low
  have pay (i) (hi : i ∈ J) := mul_nonneg rn (hn i hi)
  rw [← eq,mul_assoc X,Finset.mul_sum]
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i hi => fn i (sc hi))
    (fun i hi => pay i (sj hi)) (fun i hi => cost i (sj hi))).trans ?_
  exact mul_le_mul cap (Finset.sum_le_sum_of_subset_of_nonneg sj (fun i hi _ => pay i hi))
    (Finset.sum_nonneg fun i hi => pay i (sj hi)) xn

/-- When common receipt is small, integrate the earlier rates and
pay only the later squared column. -/
theorem CompanyRates.small_receipt
    (h : CompanyRates J F A G P Q U v W w a t b σ L C N Z D B M)
    (at' : a < t) (tb : t < b) (sp : 0 < σ) (xn : 0 ≤ X)
    (hm : NullMeasurableSet Ω (companyMeasure a t b))
    (small : ∀ z ∈ Ω, (∑ i ∈ company F A G z, w z.1 * A i z.1) ≤ X) :
    (∫ z, Ω.indicator (fun z => rectSum J P Q v z.1 z.2) z ∂companyMeasure a t b)^2 ≤
      X * ((t-a)*(b-t)) * (σ/10 * ((b-t)*(4*C*L^2*N^3))) := by
  let H (i : Lattice) (z : ℝ × ℝ) := rectRow P (fun i y => G i y ^ 2)
    (fun i => v i ^ 2) i z.1 z.2
  have hn (i) (hi : i ∈ J) (z) : 0 ≤ H i z :=
    div_nonneg (mul_nonneg (h.pn i hi z.1) (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨iH,eq⟩ := company_product (Q := fun i y => G i y ^ 2) at'.le tb.le h.pi
    (fun i hi => h.late.integrable i (h.sub hi)) (fun i => v i ^ 2)
  have cost : (∫ z, (∑ i ∈ J, H i z) ∂companyMeasure a t b) ≤
      σ/10 * ((b-t)*(4*C*L^2*N^3)) := by
    refine eq.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h.costG (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [h.left i hi]
    have vp := h.vp i hi
    apply le_of_eq
    field_simp
  have width := sub_pos.mpr at'
  have height := sub_pos.mpr tb
  obtain ⟨ig,cap⟩ := first_column at'.le tb.le (intervalIntegrable_const (c := (1:ℝ)))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at cap
  refine le_trans (company_cauchy (company_product at'.le tb.le h.pi h.qi v).1 ig iH hm
    (fun _ => zero_le_one) (fun z => Finset.sum_nonneg fun i hi => hn i hi z) xn
    (mul_pos width height) cap.le ?_) (mul_le_mul_of_nonneg_left cost (by positivity))
  intro z hz
  refine h.common_square z (fun i => w z.1 * A i z.1) (fun i => H i z) zero_le_one
    (fun i hi => mul_nonneg (zero_le_one.trans (h.weight _))
      (Finset.mem_filter.mp hi).2.1.le) (fun i hi => hn i hi z) xn (small z hz) ?_
  intro i hi
  have pp := h.pn i hi z.1
  have high := h.pl i hi z.1
  have qp := h.qn i hi z.2
  have right := pow_le_pow_left₀ qp (h.ql i hi z.2) 2
  have left : P i z.1 ^ 2 ≤ (w z.1 * A i z.1) * P i z.1 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right high pp
  simp only [H,rectRow,div_pow,mul_pow,one_mul]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul left right (sq_nonneg _) (mul_nonneg (pp.trans high) pp)) (sq_nonneg _)).trans_eq ?_
  ring

/-- When common giving is small, the earlier squared column needs
its weight. Undo that weight only in the integral Cauchy estimate. -/
theorem CompanyRates.small_giving
    (h : CompanyRates J F A G P Q U v W w a t b σ L C N Z D B M)
    (at' : a < t) (tb : t < b) (sp : 0 < σ) (dp : 0 < D) (zp : 0 < Z)
    (cp : 1 ≤ C) (yn : 0 ≤ Y)
    (hm : NullMeasurableSet Ω (companyMeasure a t b))
    (small : ∀ z ∈ Ω, (∑ i ∈ company F A G z, G i z.2) ≤ Y) :
    (∫ z, Ω.indicator (fun z => rectSum J P Q v z.1 z.2) z ∂companyMeasure a t b)^2 ≤
      Y * ((1+C)*(t-a)*(b-t)) * (σ/4*(32*(D/Z))*(4*C^2*L^2*N)) := by
  let H (i : Lattice) (z : ℝ × ℝ) := rectRow (fun i x => A i x ^ 2) Q
    (fun i => v i ^ 2) i z.1 z.2
  have hn (i) (hi : i ∈ J) (z) : 0 ≤ H i z :=
    div_nonneg (mul_nonneg (sq_nonneg _) (h.qn i hi z.2)) (sq_nonneg _)
  obtain ⟨iH,eq⟩ := company_product (P := fun i x => A i x ^ 2) at'.le tb.le
    (fun i hi => h.early.integrable i (h.sub hi)) h.qi (fun i => v i ^ 2)
  have cost : (∫ z, (∑ i ∈ J, H i z) ∂companyMeasure a t b) ≤
      σ/4*(32*(D/Z))*(4*C^2*L^2*N) := by
    refine eq.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h.costA (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [h.right i hi]
    have vp := h.vp i hi
    have nn := intervalIntegral.integral_nonneg at'.le (μ := volume)
      (f := fun x => (A i x)^2) (fun _ _ => sq_nonneg _)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.ratio i hi) (by positivity)) nn) (sq_nonneg _)).trans_eq ?_
    field_simp
  have width := sub_pos.mpr at'
  have height := sub_pos.mpr tb
  have cp' := zero_lt_one.trans_le cp
  obtain ⟨ig,eqg⟩ := first_column at'.le tb.le h.wi
  have cap := eqg.le.trans (mul_le_mul_of_nonneg_right h.wc height.le)
  refine le_trans (company_cauchy (company_product at'.le tb.le h.pi h.qi v).1 ig iH hm
    (fun _ => sq_nonneg _) (fun z => Finset.sum_nonneg fun i hi => hn i hi z) yn
    (by positivity) cap ?_) (mul_le_mul_of_nonneg_left cost (by positivity))
  intro z hz
  refine h.common_square z (fun i => G i z.2) (fun i => H i z) (sq_nonneg _)
    (fun i hi => (Finset.mem_filter.mp hi).2.2.le) (fun i hi => hn i hi z) yn (small z hz) ?_
  intro i hi
  have left := pow_le_pow_left₀ (h.pn i hi z.1) (h.pl i hi z.1) 2
  have right : Q i z.2 ^ 2 ≤ G i z.2 * Q i z.2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h.ql i hi z.2) (h.qn i hi z.2)
  simp only [H,rectRow,div_pow,mul_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul left right (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  ring

end
end APulso.CutFlow
