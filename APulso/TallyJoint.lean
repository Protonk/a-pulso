import APulso.TallyRegion

/-! Give each pair credit only at two dates with high readings
and more than 2j rows active at both. Restrict the rectangle
before removing equal and reflected pairs. -/

namespace APulso.CutFlow
open Toromi.Sobolev Set MeasureTheory
noncomputable section

/-- The contribution of one ordered pair on the selected region. -/
def regionPair (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ)
    (a t b : ℝ) (j : ℕ) (p k : Lattice) :=
  ∫ s in a..t, ∫ y in t..b,
    regionGate F A G j s y * (rectRow A G U p s y * rectRow A G U k s y)

/-- Apply the two whole-list reading tests before counting rows
common to both dates. Only pairs from distinct classes contribute. -/
def jointCredit (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ)
    (a t b : ℝ) (j : ℕ) (μ ν : ℝ) :=
  ∑ p ∈ F, ∑ k ∈ F, if k = p ∨ k = -p then 0 else
    regionPair F (highRates F A a t μ) (highRates F G t b ν) U a t b j p k

variable {F : Finset Lattice} {A G : Lattice → ℝ → ℝ} {U : Lattice → ℝ}
  {a t b : ℝ} {p k : Lattice}

/-- Keep the same two names on both sides of the comparison.
Removing the gate gives a product of two inner products. -/
theorem regionPair_le (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (j : ℕ) (hp : p ∈ F) (hk : k ∈ F) :
    regionPair F A G U a t b j p k ≤
      min (∫ s in a..t, A p s * A k s) (∫ y in t..b, G p y * G k y) := by
  have den := mul_pos (hU p hp) (hU k hk)
  have upper := ((hA.integrable_product hp hk).mul_const
    (∫ y in t..b, G p y * G k y)).div_const (U p * U k)
  have le : regionPair F A G U a t b j p k ≤
      ∫ s in a..t, A p s * A k s * (∫ y in t..b, G p y * G k y) / (U p * U k) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hA.ordered
      (regionOuter_integrable hA hG j hp hk) upper ?_
    intro s hs
    have hi := ((hG.integrable_product hp hk).const_mul (A p s * A k s)).div_const (U p * U k)
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hG.ordered
      (regionInner_integrable hG A j s hp hk) hi ?_
    intro y hy
    have nn := div_nonneg (mul_nonneg
      (mul_nonneg (hA.nonneg p hp s hs) (hA.nonneg k hk s hs))
      (mul_nonneg (hG.nonneg p hp y hy) (hG.nonneg k hk y hy))) den.le
    rw [rectRow,rectRow,div_mul_div_comm,mul_mul_mul_comm (A p s) (G p y)]
    exact mul_le_of_le_one_left nn (regionGate_le_one F A G j s y)
  rw [intervalIntegral.integral_div,intervalIntegral.integral_mul_const] at le
  refine le.trans ?_
  rw [div_le_iff₀ den,min_mul_of_nonneg _ _ den.le]
  exact le_min (mul_le_mul_of_nonneg_left (hG.pair_le hU hp hk) (hA.pair_nonneg hp hk))
    ((mul_le_mul_of_nonneg_right (hA.pair_le hU hp hk) (hG.pair_nonneg hp hk)).trans_eq
      (mul_comm _ _))

private theorem high_pair_le (hA : RectRates F A U a t) (μ : ℝ)
    (hp : p ∈ F) (hk : k ∈ F) :
    (∫ s in a..t, highRates F A a t μ p s * highRates F A a t μ k s) ≤
      ∫ s in a..t, A p s * A k s := by
  refine intervalIntegral.integral_mono_on_of_le_Ioo hA.ordered
    ((hA.high μ).integrable_product hp hk) (hA.integrable_product hp hk) ?_
  intro s hs
  unfold highRates
  split
  · exact le_rfl
  · rw [zero_mul]
    exact mul_nonneg (hA.nonneg p hp s hs) (hA.nonneg k hk s hs)

theorem jointCredit_le (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (j : ℕ) (μ ν : ℝ) :
    jointCredit F A G U a t b j μ ν ≤ twoCredit F A G a t b := by
  unfold jointCredit twoCredit
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => ?_
  split
  · exact le_rfl
  exact (regionPair_le (hA.high μ) (hG.high ν) hU j hp hk).trans
    (min_le_min (high_pair_le hA μ hp hk) (high_pair_le hG ν hp hk))

/-- Expand only after choosing the region. Its indicator is the same
for every ordered pair. -/
theorem regionPair_sum (hA : RectRates F A U a t) (hG : RectRates F G U t b) (j : ℕ) :
    (∫ s in a..t, ∫ y in t..b, regionGate F A G j s y * (rectSum F A G U s y)^2) =
      ∑ p ∈ F, ∑ k ∈ F, regionPair F A G U a t b j p k := by
  let f (i : Lattice × Lattice) (s y : ℝ) :=
    regionGate F A G j s y * (rectRow A G U i.1 s y * rectRow A G U i.2 s y)
  have inner (s) (i) (hi : i ∈ F ×ˢ F) : IntervalIntegrable (f i s) volume t b :=
    regionInner_integrable hG A j s (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hi).2
  have outer (i) (hi : i ∈ F ×ˢ F) :
      IntervalIntegrable (fun s => ∫ y in t..b, f i s y) volume a t :=
    regionOuter_integrable hA hG j (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hi).2
  have eq (s y) : regionGate F A G j s y * (rectSum F A G U s y)^2 =
      ∑ i ∈ F ×ˢ F, f i s y := by
    rw [rectSum,sq,Finset.sum_mul_sum,Finset.sum_product]
    simp only [Finset.mul_sum,f]
  simp_rw [eq,intervalIntegral.integral_finsetSum (inner _)]
  rw [intervalIntegral.integral_finsetSum outer,Finset.sum_product]
  rfl

private theorem region_le_jointCredit (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (j : ℕ) (μ ν : ℝ) :
    let A' := highRates F A a t μ
    let G' := highRates F G t b ν
    (∫ s in a..t, ∫ y in t..b, regionGate F A' G' j s y * (rectSum F A' G' U s y)^2) ≤
      jointCredit F A G U a t b j μ ν + 2 * ∫ y in t..b, ∑ p ∈ F, (G p y)^2 := by
  dsimp only
  rw [regionPair_sum (hA.high μ) (hG.high ν)]
  refine hG.omitPairs _ fun p hp k hk => ?_
  exact (regionPair_le (hA.high μ) (hG.high ν) hU j hp hk).trans
    ((min_le_right _ _).trans (high_pair_le hG ν hp hk))

/-- The two threshold tests cost their squared levels. The later
diagonal pays for low counts and for equal or reflected pairs. -/
theorem rectMass_le_jointCredit (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (j : ℕ) (μ ν : ℝ) :
    rectMass F A G U a t b ≤ jointCredit F A G U a t b j μ ν +
      (2*(j:ℝ)+2) * (∫ y in t..b, ∑ p ∈ F, (G p y)^2) + μ^2 + ν^2 := by
  have large := rectMass_le_region (hA.high μ) (hG.high ν) hU j
  have diagonal := mul_le_mul_of_nonneg_left (hG.high_diagonal ν)
    (show 0 ≤ 2*(j:ℝ) by positivity)
  linarith only [rectMass_high hA hG hU μ ν,large,diagonal,
    region_le_jointCredit hA hG hU j μ ν]

end
end APulso.CutFlow
