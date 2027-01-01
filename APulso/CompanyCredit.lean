import APulso.CompanyRates

/-! On any chosen set of date pairs, credit only distinct classes
where both readings and the common count pass their tests. -/

namespace APulso.CutFlow
open Toromi.Sobolev Set MeasureTheory Filter
noncomputable section

/-- Ordered pairs from different classes contribute at these very dates. -/
def commonDensity (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ)
    (j : ℕ) (z : ℝ × ℝ) :=
  regionGate F A G j z.1 z.2 * ∑ p ∈ F, ∑ k ∈ F, if k = p ∨ k = -p then 0 else
    rectRow A G U p z.1 z.2 * rectRow A G U k z.1 z.2

def commonCredit (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ)
    (a t b : ℝ) (j : ℕ) (μ ν : ℝ) (Ω : Set (ℝ × ℝ)) :=
  ∫ z, Ω.indicator (commonDensity F (highRates F A a t μ) (highRates F G t b ν) U j) z
    ∂companyMeasure a t b

variable {F : Finset Lattice} {A G : Lattice → ℝ → ℝ} {U : Lattice → ℝ}
  {a t b μ ν : ℝ} {j : ℕ} {Ω : Set (ℝ × ℝ)}

private theorem company_dates (a t b : ℝ) :
    ∀ᵐ z ∂companyMeasure a t b, z.1 ∈ Ioo a t ∧ z.2 ∈ Ioo t b := by
  rw [companyMeasure,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem density_high (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ)
    (a t b : ℝ) (j : ℕ) (μ ν : ℝ) (z : ℝ × ℝ) :
    commonDensity F (highRates F A a t μ) (highRates F G t b ν) U j z =
      if μ < Real.sqrt (t-a) * (∑ p ∈ F, A p z.1) ∧ ν < Real.sqrt (b-t) * (∑ p ∈ F, G p z.2)
      then commonDensity F A G U j z else 0 := by
  by_cases lo : μ < Real.sqrt (t-a) * (∑ p ∈ F, A p z.1)
  · by_cases hi : ν < Real.sqrt (b-t) * (∑ p ∈ F, G p z.2)
    · simp only [commonDensity,regionGate,rectRow,highRates,lo,hi,if_true,and_self]
    · simp [commonDensity,rectRow,highRates,hi]
  · simp [commonDensity,rectRow,highRates,lo]

private theorem density_bounds (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (j : ℕ) (μ ν : ℝ) :
    ∀ᵐ z ∂companyMeasure a t b,
      let D := commonDensity F (highRates F A a t μ) (highRates F G t b ν) U j z
      0 ≤ D ∧ D ≤ (rectSum F A G U z.1 z.2)^2 := by
  filter_upwards [company_dates a t b] with z hz
  dsimp only
  rw [density_high]
  split
  · have row (p) (hp : p ∈ F) : 0 ≤ rectRow A G U p z.1 z.2 :=
      div_nonneg (mul_nonneg (hA.nonneg p hp z.1 hz.1) (hG.nonneg p hp z.2 hz.2)) (hU p hp).le
    have nn : 0 ≤ ∑ p ∈ F, ∑ k ∈ F, if k = p ∨ k = -p then 0 else
        rectRow A G U p z.1 z.2 * rectRow A G U k z.1 z.2 :=
      Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun k hk =>
        ite_nonneg le_rfl (mul_nonneg (row p hp) (row k hk))
    refine ⟨mul_nonneg (regionGate_nonneg ..) nn,
      (mul_le_of_le_one_left nn (regionGate_le_one ..)).trans ?_⟩
    rw [rectSum,sq,Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => ?_
    split
    · exact mul_nonneg (row p hp) (row k hk)
    · exact le_rfl
  · exact ⟨le_rfl,sq_nonneg _⟩

/-- Positivity selects one pair in the prescribed set satisfying
all three strict tests on the original rates. -/
theorem commonCredit_pos (pos : 0 < commonCredit F A G U a t b j μ ν Ω) :
    ∃ z ∈ Ω, z.1 ∈ Ioo a t ∧ z.2 ∈ Ioo t b ∧ 2*j < (company F A G z).card ∧
      μ < Real.sqrt (t-a) * (∑ p ∈ F, A p z.1) ∧
      ν < Real.sqrt (b-t) * (∑ p ∈ F, G p z.2) := by
  by_contra none
  apply (not_le.mpr pos)
  apply integral_nonpos_of_ae
  filter_upwards [company_dates a t b] with z hz
  change Ω.indicator _ z ≤ 0
  by_cases mem : z ∈ Ω
  · rw [indicator_of_mem mem,density_high]
    split
    · rename_i pass
      have few : ¬2*j < (company F A G z).card := fun many =>
        none ⟨z,mem,hz.1,hz.2,many,pass⟩
      unfold company at few
      rw [commonDensity,regionGate,if_neg few,zero_mul]
    · exact le_rfl
  · rw [indicator_of_notMem mem]

/-- Fubini identifies the full product integral with the original
sum of iterated integrals, pair by pair. -/
private theorem density_integral (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (j : ℕ) :
    Integrable (commonDensity F A G U j) (companyMeasure a t b) ∧
    (∫ z, commonDensity F A G U j z ∂companyMeasure a t b) =
      ∑ p ∈ F, ∑ k ∈ F, if k = p ∨ k = -p then 0 else regionPair F A G U a t b j p k := by
  let term (p k : Lattice) (z : ℝ × ℝ) := if k = p ∨ k = -p then 0 else
    regionGate F A G j z.1 z.2 * (rectRow A G U p z.1 z.2 * rectRow A G U k z.1 z.2)
  have eq : commonDensity F A G U j = fun z => ∑ p ∈ F, ∑ k ∈ F, term p k z := by
    funext z
    simp only [commonDensity,Finset.mul_sum,mul_ite,mul_zero,term]
  have each (p) (hp : p ∈ F) (k) (hk : k ∈ F) :
      Integrable (term p k) (companyMeasure a t b) := by
    by_cases dropped : k = p ∨ k = -p
    · simp [term,dropped]
    simp only [term,if_neg dropped]
    exact region_integrable hA hG j (rectRow_mul_integrable hA hG hp hk)
  have row (p) (hp : p ∈ F) := integrable_finsetSum F (each p hp)
  rw [eq]
  refine ⟨integrable_finsetSum F row,?_⟩
  rw [integral_finsetSum F row]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum F (each p hp)]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases dropped : k = p ∨ k = -p
  · simp [term,dropped]
  simp only [term,if_neg dropped,companyMeasure,regionPair]
  rw [integral_prod _ (region_integrable hA hG j (rectRow_mul_integrable hA hG hp hk))]
  simp_rw [intervalIntegral.integral_of_le hG.ordered,intervalIntegral.integral_of_le hA.ordered,
    integral_Ioc_eq_integral_Ioo]

theorem commonCredit_univ (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (j : ℕ) (μ ν : ℝ) :
    commonCredit F A G U a t b j μ ν univ = jointCredit F A G U a t b j μ ν := by
  rw [commonCredit,indicator_univ]
  exact (density_integral (hA.high μ) (hG.high ν) j).2

theorem commonCredit_le (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (hΩ : NullMeasurableSet Ω (companyMeasure a t b))
    (j : ℕ) (μ ν : ℝ) :
    commonCredit F A G U a t b j μ ν Ω ≤ jointCredit F A G U a t b j μ ν := by
  obtain ⟨hi,eq⟩ := density_integral (hA.high μ) (hG.high ν) j
  refine (integral_mono_ae (hi.indicator₀ hΩ) hi ?_).trans_eq eq
  filter_upwards [density_bounds hA hG hU j μ ν] with z hz
  by_cases mem : z ∈ Ω
  · rw [indicator_of_mem mem]
  · rw [indicator_of_notMem mem]
    exact hz.1

theorem company_square_integrable (hA : RectRates F A U a t) (hG : RectRates F G U t b) :
    Integrable (fun z => (rectSum F A G U z.1 z.2)^2) (companyMeasure a t b) := by
  simp only [rectSum,sq,Finset.sum_mul_sum]
  exact integrable_finsetSum F fun _ hp =>
    integrable_finsetSum F fun _ hk => rectRow_mul_integrable hA hG hp hk

theorem company_square_integral (hA : RectRates F A U a t) (hG : RectRates F G U t b) :
    (∫ z, (rectSum F A G U z.1 z.2)^2 ∂companyMeasure a t b) = rectMass F A G U a t b := by
  rw [companyMeasure,integral_prod _ (company_square_integrable hA hG)]
  unfold rectMass
  simp_rw [intervalIntegral.integral_of_le hG.ordered,intervalIntegral.integral_of_le hA.ordered,
    integral_Ioc_eq_integral_Ioo]

/-- Restricting the dates can only decrease the gap between the full
square and credit. The same diagonal and threshold costs suffice. -/
theorem companyMass_le_commonCredit (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (hΩ : NullMeasurableSet Ω (companyMeasure a t b))
    (j : ℕ) (μ ν : ℝ) :
    (∫ z, Ω.indicator (fun z => (rectSum F A G U z.1 z.2)^2) z ∂companyMeasure a t b) ≤
      commonCredit F A G U a t b j μ ν Ω +
      (2*(j:ℝ)+2) * (∫ y in t..b, ∑ p ∈ F, (G p y)^2) + μ^2 + ν^2 := by
  obtain ⟨hi,eq⟩ := density_integral (hA.high μ) (hG.high ν) j
  have qi := company_square_integrable hA hG
  have gap := integral_mono_ae ((qi.indicator₀ hΩ).sub (hi.indicator₀ hΩ)) (qi.sub hi) (by
    filter_upwards [density_bounds hA hG hU j μ ν] with z hz
    simp only [Pi.sub_apply]
    by_cases mem : z ∈ Ω
    · simp only [indicator_of_mem mem,le_refl]
    · simp only [indicator_of_notMem mem,sub_zero]
      exact sub_nonneg.mpr hz.2)
  simp only [Pi.sub_apply] at gap
  rw [integral_sub (qi.indicator₀ hΩ) (hi.indicator₀ hΩ),integral_sub qi hi,
    company_square_integral hA hG,eq] at gap
  have bound := rectMass_le_jointCredit hA hG hU j μ ν
  unfold jointCredit at bound
  unfold commonCredit
  linarith only [gap,bound]

end
end APulso.CutFlow
