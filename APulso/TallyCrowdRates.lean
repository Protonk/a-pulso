import APulso.TallyRectangle

/-! Restrict the rectangle to dates when each column has a large reading.
A fixed receipt date costs at most the square of the sum of its rates
after integration in the giving date. Swap the columns to use this twice. -/

namespace APulso.CutFlow
open Toromi.Sobolev Set MeasureTheory
noncomputable section

/-- At a date passing the test, keep every rate in this column. -/
def highRates (F : Finset Lattice) (A : Lattice → ℝ → ℝ) (a t μ : ℝ)
    (p : Lattice) (s : ℝ) :=
  if μ < Real.sqrt (t-a) * ∑ k ∈ F, A k s then A p s else 0

variable {F : Finset Lattice} {A G : Lattice → ℝ → ℝ} {U : Lattice → ℝ}
  {a t b c : ℝ}

private theorem highRates_sq_le (F : Finset Lattice) (A : Lattice → ℝ → ℝ)
    (a t μ : ℝ) (p : Lattice) (s : ℝ) :
    (highRates F A a t μ p s)^2 ≤ (A p s)^2 := by
  unfold highRates
  split
  · exact le_rfl
  · simpa using sq_nonneg (A p s)

namespace RectRates
variable (hA : RectRates F A U a t)
include hA

theorem high (μ : ℝ) : RectRates F (highRates F A a t μ) U a t := by
  have meas := F.aestronglyMeasurable_fun_sum (fun _ hp => hA.measurable_rate hp)
  have pass := nullMeasurableSet_lt (aemeasurable_const (b := μ))
    (meas.aemeasurable.const_mul (Real.sqrt (t-a)))
  have each (p) (hp : p ∈ F) :
      IntervalIntegrable (fun s => (highRates F A a t μ p s)^2) volume a t := by
    have hi := hA.integrable p hp
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hA.ordered] at hi ⊢
    have eq : (fun s => (highRates F A a t μ p s)^2) =
        {s | μ < Real.sqrt (t-a) * ∑ k ∈ F, A k s}.indicator (fun s => (A p s)^2) := by
      funext s
      simp [Set.indicator,highRates,ite_pow]
    rw [eq]
    exact Integrable.indicator₀ hi pass
  refine ⟨hA.ordered,fun p hp s hs => ite_nonneg (hA.nonneg p hp s hs) le_rfl,each,?_⟩
  intro p hp
  exact le_trans (intervalIntegral.integral_mono_on hA.ordered (each p hp)
    (hA.integrable p hp) (fun s _ => highRates_sq_le F A a t μ p s)) (hA.bound p hp)

theorem sumSquares :
    IntervalIntegrable (fun s => ∑ p ∈ F, (A p s)^2) volume a t := by
  let f (p : Lattice) (s : ℝ) := (A p s)^2
  change IntervalIntegrable (fun s => ∑ p ∈ F, f p s) volume a t
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum (f := f) F hA.integrable

theorem high_diagonal (μ : ℝ) :
    (∫ s in a..t, ∑ p ∈ F, (highRates F A a t μ p s)^2) ≤
      ∫ s in a..t, ∑ p ∈ F, (A p s)^2 := by
  exact intervalIntegral.integral_mono_on hA.ordered (hA.high μ).sumSquares hA.sumSquares
    (fun s _ => Finset.sum_le_sum fun p _ => highRates_sq_le F A a t μ p s)

end RectRates

/-- For fixed s, use the nonnegative A p s as Cauchy–Schwarz weights.
The normalizer absorbs the integral of each remaining square. -/
private theorem rectSlice_le (hG : RectRates F G U c b) (hU : ∀ p ∈ F, 0 < U p)
    (A : Lattice → ℝ → ℝ) (s : ℝ) (hn : ∀ p ∈ F, 0 ≤ A p s) :
    (∫ y in c..b, (rectSum F A G U s y)^2) ≤ (∑ p ∈ F, A p s)^2 := by
  let R (p : Lattice) (y : ℝ) := A p s * (G p y)^2 / (U p)^2
  have each (p) (hp : p ∈ F) : IntervalIntegrable (R p) volume c b :=
    ((hG.integrable p hp).const_mul (A p s)).div_const _
  have sum : IntervalIntegrable (fun y => ∑ p ∈ F, R p y) volume c b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have le := intervalIntegral.integral_mono_on hG.ordered (rectInner_integrable hG A s)
    (sum.const_mul (∑ p ∈ F, A p s)) (fun y _ =>
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F hn
        (fun p hp => div_nonneg (mul_nonneg (hn p hp) (sq_nonneg _)) (sq_nonneg _))
        (fun p _ => by simp only [rectRow,div_pow,mul_pow]; exact le_of_eq (by ring)))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum each] at le
  rw [sq]
  refine le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_)
    (Finset.sum_nonneg hn))
  unfold R
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    div_le_iff₀ (sq_pos_of_pos (hU p hp))]
  exact mul_le_mul_of_nonneg_left (hG.bound p hp) (hn p hp)

private theorem rectIntegral_high (hA : RectRates F A U a t) (hG : RectRates F G U c b)
    (hU : ∀ p ∈ F, 0 < U p) (μ : ℝ) :
    (∫ s in a..t, ∫ y in c..b, (rectSum F A G U s y)^2) ≤
      (∫ s in a..t, ∫ y in c..b, (rectSum F (highRates F A a t μ) G U s y)^2) + μ^2 := by
  rcases hA.ordered.eq_or_lt with rfl|lt
  · simpa using sq_nonneg μ
  have hi := rectOuter_integrable (hA.high μ) hG
  have cost := intervalIntegrable_const (μ := volume) (a := a) (b := t) (c := μ^2 / (t-a))
  have claim := intervalIntegral.integral_mono_on_of_le_Ioo hA.ordered
    (rectOuter_integrable hA hG) (hi.add cost)
  rw [intervalIntegral.integral_add hi cost,intervalIntegral.integral_const,smul_eq_mul,
    mul_div_cancel₀ _ (sub_pos.mpr lt).ne'] at claim
  apply claim
  intro s hs
  have nn (p) (hp : p ∈ F) := hA.nonneg p hp s hs
  by_cases h : μ < Real.sqrt (t-a) * ∑ p ∈ F, A p s
  · simp only [rectSum,rectRow,highRates,if_pos h]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_nonneg.mpr lt.le))
  refine (rectSlice_le hG hU A s nn).trans (le_add_of_nonneg_of_le
    (intervalIntegral.integral_nonneg hG.ordered fun _ _ => sq_nonneg _) ?_)
  rw [le_div_iff₀ (sub_pos.mpr lt),mul_comm]
  have cap := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg nn))
    (le_of_not_gt h) 2
  rwa [mul_pow,Real.sq_sqrt (sub_nonneg.mpr lt.le)] at cap

/-- Discarding low dates in either column costs at most the sum of
the two squared thresholds. Both tests use the whole list F. -/
theorem rectMass_high (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (μ ν : ℝ) :
    rectMass F A G U a t b ≤
      rectMass F (highRates F A a t μ) (highRates F G t b ν) U a t b + μ^2 + ν^2 := by
  have first := rectIntegral_high hA hG hU μ
  have second := rectIntegral_high hG (hA.high μ) hU ν
  simp_rw [rectSum_swap F G,rectSum_swap F (highRates F G t b ν)] at second
  rw [rectMass_swap (hA.high μ) (hG.high ν)]
  change rectMass F A G U a t b ≤ rectMass F (highRates F A a t μ) G U a t b + μ^2 at first
  rw [rectMass_swap (hA.high μ) hG] at first
  linarith only [first,second]

end
end APulso.CutFlow
