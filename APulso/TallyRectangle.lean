import APulso.CutCoincidence

/-! Keep the same ordered pair of Fourier rows on two intervals.
The earlier rates can already include a weight. Each row uses one
normalizer for both intervals. Expand the square on the rectangle
before bounding either entry of an ordered pair. -/

namespace APulso.CutFlow
open Toromi.Sobolev Filter Set MeasureTheory
noncomputable section

/-- One column of rates. Nonnegativity is needed only in the interior. -/
structure RectRates (F : Finset Lattice) (A : Lattice → ℝ → ℝ)
    (U : Lattice → ℝ) (a t : ℝ) : Prop where
  ordered : a ≤ t
  nonneg : ∀ p ∈ F, ∀ s ∈ Ioo a t, 0 ≤ A p s
  integrable : ∀ p ∈ F, IntervalIntegrable (fun s => (A p s)^2) volume a t
  bound : ∀ p ∈ F, (∫ s in a..t, (A p s)^2) ≤ (U p)^2

def rectRow (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ) (p : Lattice) (s y : ℝ) :=
  A p s * G p y / U p

def rectSum (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ) (s y : ℝ) :=
  ∑ p ∈ F, rectRow A G U p s y

def rectMass (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ) (a t b : ℝ) :=
  ∫ s in a..t, ∫ y in t..b, (rectSum F A G U s y)^2

variable {F : Finset Lattice} {A G : Lattice → ℝ → ℝ} {U : Lattice → ℝ}
  {a t b c : ℝ} {p k : Lattice}

namespace RectRates
variable (h : RectRates F A U a t)
include h

theorem measurable_rate (hp : p ∈ F) :
    AEStronglyMeasurable (A p) (volume.restrict (Ioo a t)) := by
  have hi := h.integrable p hp
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.ordered] at hi
  apply (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  exact Real.sqrt_sq (h.nonneg p hp s hs)

theorem integrable_rate (hp : p ∈ F) : IntervalIntegrable (A p) volume a t := by
  have major := (h.integrable p hp).add (intervalIntegrable_const (c := (1:ℝ)))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.ordered] at major ⊢
  refine Integrable.mono' major (h.measurable_rate hp) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (h.nonneg p hp s hs)]
  nlinarith only [sq_nonneg (A p s - 1), sq_nonneg (A p s)]

theorem integrable_product (hp : p ∈ F) (hk : k ∈ F) :
    IntervalIntegrable (fun s => A p s * A k s) volume a t := by
  have major := (h.integrable p hp).add (h.integrable k hk)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.ordered] at major ⊢
  refine Integrable.mono' major ((h.measurable_rate hp).mul (h.measurable_rate hk)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg p hp s hs) (h.nonneg k hk s hs))]
  nlinarith only [sq_nonneg (A p s - A k s), sq_nonneg (A p s), sq_nonneg (A k s)]

theorem pair_nonneg (hp : p ∈ F) (hk : k ∈ F) :
    0 ≤ ∫ s in a..t, A p s * A k s := by
  have le := intervalIntegral.integral_mono_on_of_le_Ioo h.ordered
    (intervalIntegrable_const (c := (0:ℝ))) (h.integrable_product hp hk)
    (fun s hs => mul_nonneg (h.nonneg p hp s hs) (h.nonneg k hk s hs))
  simpa using le

/-- Integrate the square of U k * A p − U p * A k to bound the product. -/
theorem pair_le (hU : ∀ i ∈ F, 0 < U i) (hp : p ∈ F) (hk : k ∈ F) :
    (∫ s in a..t, A p s * A k s) ≤ U p * U k := by
  have ip := (h.integrable p hp).const_mul ((U k)^2)
  have ik := (h.integrable k hk).const_mul ((U p)^2)
  have le := intervalIntegral.integral_mono_on h.ordered
    ((h.integrable_product hp hk).const_mul (2 * U p * U k)) (ip.add ik)
    (fun s _ => by nlinarith only [sq_nonneg (U k * A p s - U p * A k s)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ip ik,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at le
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos zero_lt_two (hU p hp)) (hU k hk))
  linarith only [le, mul_le_mul_of_nonneg_left (h.bound p hp) (sq_nonneg (U k)),
    mul_le_mul_of_nonneg_left (h.bound k hk) (sq_nonneg (U p))]

end RectRates

/- A finite sum of separated terms occurs twice, indexed first by rows
and then by pairs. The intervals need not share an endpoint. -/
section
variable {ι : Type*} {S : Finset ι} {f g : ι → ℝ → ℝ}

private theorem sum_integrable (h : ∀ i ∈ S, IntervalIntegrable (f i) volume a t) :
    IntervalIntegrable (fun s => ∑ i ∈ S, f i s) volume a t := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum S h

private theorem factorInner (ig : ∀ i ∈ S, IntervalIntegrable (g i) volume c b)
    (v u : ι → ℝ) :
    IntervalIntegrable (fun y => ∑ i ∈ S, v i * g i y / u i) volume c b ∧
    (∫ y in c..b, ∑ i ∈ S, v i * g i y / u i) =
      ∑ i ∈ S, v i * (∫ y in c..b, g i y) / u i := by
  have each (i) (hi : i ∈ S) := ((ig i hi).const_mul (v i)).div_const (u i)
  constructor
  · exact sum_integrable each
  rw [intervalIntegral.integral_finsetSum each]
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]

private theorem factorOuter (ifn : ∀ i ∈ S, IntervalIntegrable (f i) volume a t)
    (ig : ∀ i ∈ S, IntervalIntegrable (g i) volume c b) (u : ι → ℝ) :
    IntervalIntegrable (fun s => ∫ y in c..b, ∑ i ∈ S, f i s * g i y / u i) volume a t ∧
    (∫ s in a..t, ∫ y in c..b, ∑ i ∈ S, f i s * g i y / u i) =
      ∑ i ∈ S, (∫ s in a..t, f i s) * (∫ y in c..b, g i y) / u i := by
  have inner (s : ℝ) := (factorInner ig (fun i => f i s) u).2
  have each (i) (hi : i ∈ S) :=
    ((ifn i hi).mul_const (∫ y in c..b, g i y)).div_const (u i)
  simp_rw [inner]
  constructor
  · exact sum_integrable each
  rw [intervalIntegral.integral_finsetSum each]
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_mul_const]

end

theorem rectRaw_integral (hA : ∀ p ∈ F, IntervalIntegrable (A p) volume a t)
    (hG : ∀ p ∈ F, IntervalIntegrable (G p) volume t b) (U : Lattice → ℝ) :
    IntervalIntegrable (fun s => ∫ y in t..b, rectSum F A G U s y) volume a t ∧
    (∫ s in a..t, ∫ y in t..b, rectSum F A G U s y) =
      ∑ p ∈ F, (∫ s in a..t, A p s) * (∫ y in t..b, G p y) / U p :=
  factorOuter hA hG U

theorem rectSum_swap (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ)
    (s y : ℝ) : rectSum F A G U s y = rectSum F G A U y s := by
  exact Finset.sum_congr rfl fun p _ => by rw [rectRow,rectRow,mul_comm]

theorem rectLinearInner_integrable (hG : RectRates F G U c b) (A : Lattice → ℝ → ℝ) (s : ℝ) :
    IntervalIntegrable (rectSum F A G U s) volume c b :=
  (factorInner (fun _ hi => hG.integrable_rate hi) (fun p => A p s) U).1

theorem rectLinearOuter_integrable (hA : RectRates F A U a t) (hG : RectRates F G U c b) :
    IntervalIntegrable (fun s => ∫ y in c..b, rectSum F A G U s y) volume a t :=
  (factorOuter (fun _ hi => hA.integrable_rate hi) (fun _ hi => hG.integrable_rate hi) U).1

theorem rectLinear_expand (hA : RectRates F A U a t) (hG : RectRates F G U c b) :
    (∫ s in a..t, ∫ y in c..b, rectSum F A G U s y) =
      ∑ p ∈ F, (∫ s in a..t, A p s) * (∫ y in c..b, G p y) / U p :=
  (factorOuter (fun _ hi => hA.integrable_rate hi) (fun _ hi => hG.integrable_rate hi) U).2

private theorem rectSum_sq (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ)
    (s y : ℝ) :
    (rectSum F A G U s y)^2 = ∑ i ∈ F ×ˢ F,
      (A i.1 s * A i.2 s) * (G i.1 y * G i.2 y) / (U i.1 * U i.2) := by
  rw [rectSum,sq,Finset.sum_mul_sum,Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [rectRow,div_mul_div_comm]
  ring

private theorem RectRates.products (h : RectRates F A U a t)
    (i : Lattice × Lattice) (hi : i ∈ F ×ˢ F) :
    IntervalIntegrable (fun s => A i.1 s * A i.2 s) volume a t :=
  h.integrable_product (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hi).2

theorem rectInner_integrable (hG : RectRates F G U c b) (A : Lattice → ℝ → ℝ) (s : ℝ) :
    IntervalIntegrable (fun y => (rectSum F A G U s y)^2) volume c b := by
  simp_rw [rectSum_sq]
  exact (factorInner hG.products (fun i => A i.1 s * A i.2 s) (fun i => U i.1 * U i.2)).1

theorem rectOuter_integrable (hA : RectRates F A U a t) (hG : RectRates F G U c b) :
    IntervalIntegrable (fun s => ∫ y in c..b, (rectSum F A G U s y)^2) volume a t := by
  simp_rw [rectSum_sq]
  exact (factorOuter hA.products hG.products (fun i => U i.1 * U i.2)).1

theorem rectIntegral_expand (hA : RectRates F A U a t) (hG : RectRates F G U c b) :
    (∫ s in a..t, ∫ y in c..b, (rectSum F A G U s y)^2) =
      ∑ p ∈ F, ∑ k ∈ F, (∫ s in a..t, A p s * A k s) *
        (∫ y in c..b, G p y * G k y) / (U p * U k) := by
  simp_rw [rectSum_sq]
  have eq := (factorOuter hA.products hG.products (fun i => U i.1 * U i.2)).2
  rw [Finset.sum_product] at eq
  exact eq

theorem rectMass_expand (hA : RectRates F A U a t) (hG : RectRates F G U t b) :
    rectMass F A G U a t b =
      ∑ p ∈ F, ∑ k ∈ F, (∫ s in a..t, A p s * A k s) *
        (∫ y in t..b, G p y * G k y) / (U p * U k) :=
  rectIntegral_expand hA hG

theorem rectMass_swap (hA : RectRates F A U a t) (hG : RectRates F G U t b) :
    rectMass F A G U a t b = ∫ y in t..b, ∫ s in a..t, (rectSum F A G U s y)^2 := by
  simp_rw [rectMass_expand hA hG,rectSum_swap F A G,rectIntegral_expand hG hA]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- Credit the smaller entry of each ordered pair before summing.
The diagonal and reflected pairs are still present on both sides. -/
theorem rectMass_le (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) :
    rectMass F A G U a t b ≤ ∑ p ∈ F, ∑ k ∈ F,
      min (∫ s in a..t, A p s * A k s) (∫ y in t..b, G p y * G k y) := by
  rw [rectMass_expand hA hG]
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => ?_
  rw [div_le_iff₀ (mul_pos (hU p hp) (hU k hk)), min_mul_of_nonneg _ _ (mul_pos
    (hU p hp) (hU k hk)).le]
  exact le_min (mul_le_mul_of_nonneg_left (hG.pair_le hU hp hk) (hA.pair_nonneg hp hk))
    ((mul_le_mul_of_nonneg_right (hA.pair_le hU hp hk) (hG.pair_nonneg hp hk)).trans_eq
      (mul_comm _ _))

end
end APulso.CutFlow
