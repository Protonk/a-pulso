import APulso.TallyCrowd

/-! Keep only pairs of dates with more than 2j rows active at both dates.
The region need not be a product. Count active rows by a finite sum of
indicators to obtain measurability on the rectangle and on each slice. -/

namespace APulso.CutFlow
open Toromi.Sobolev Set MeasureTheory Filter
noncomputable section

def regionGate (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (j : ℕ) (s y : ℝ) : ℝ :=
  if 2*j < (F.filter fun p => 0 < A p s ∧ 0 < G p y).card then 1 else 0

theorem regionGate_nonneg (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (j : ℕ) (s y : ℝ) :
    0 ≤ regionGate F A G j s y := ite_nonneg zero_le_one le_rfl

theorem regionGate_le_one (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (j : ℕ) (s y : ℝ) :
    regionGate F A G j s y ≤ 1 := by
  unfold regionGate
  split <;> simp

variable {F : Finset Lattice} {A G : Lattice → ℝ → ℝ} {U : Lattice → ℝ}
  {a t b : ℝ} {p k : Lattice}

private theorem gate_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (x y : α → ℝ) (hA : ∀ p ∈ F, AEMeasurable (A p ∘ x) μ)
    (hG : ∀ p ∈ F, AEMeasurable (G p ∘ y) μ) (j : ℕ) {f : α → ℝ} (hi : Integrable f μ) :
    Integrable (fun z => regionGate F A G j (x z) (y z) * f z) μ := by
  let S (p : Lattice) := {z | 0 < A p (x z) ∧ 0 < G p (y z)}
  have each (p) (hp : p ∈ F) : NullMeasurableSet (S p) μ :=
    (nullMeasurableSet_lt aemeasurable_const (hA p hp)).inter
      (nullMeasurableSet_lt aemeasurable_const (hG p hp))
  have count := F.aemeasurable_fun_sum (fun p hp =>
    (aemeasurable_const (b := (1:ℝ))).indicator₀ (each p hp))
  have pass := nullMeasurableSet_lt (aemeasurable_const (b := ((2*j:ℕ):ℝ))) count
  apply (hi.indicator₀ pass).congr
  exact Eventually.of_forall fun z => by
    simp only [S,Set.indicator,mem_ofPred_eq,Finset.sum_boole,Nat.cast_lt,regionGate,
      ite_mul,one_mul,zero_mul]

private theorem row_mul (A G : Lattice → ℝ → ℝ) (U : Lattice → ℝ) (p k : Lattice) (s y : ℝ) :
    rectRow A G U p s y * rectRow A G U k s y =
      (A p s * A k s) * (G p y * G k y) / (U p * U k) := by
  simp only [rectRow,div_mul_div_comm]
  ring

theorem regionInner_integrable (hG : RectRates F G U t b) (A : Lattice → ℝ → ℝ)
    (j : ℕ) (s : ℝ) (hp : p ∈ F) (hk : k ∈ F) :
    IntervalIntegrable (fun y => regionGate F A G j s y *
      (rectRow A G U p s y * rectRow A G U k s y)) volume t b := by
  have hi := hG.integrable_product hp hk
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hG.ordered] at hi ⊢
  simp_rw [row_mul]
  exact gate_integrable (F := F) (A := A) (G := G) (fun _ => s) id
    (fun _ _ => aemeasurable_const) (fun _ h => (hG.measurable_rate h).aemeasurable) j
    (((show Integrable _ _ from hi).const_mul _).div_const _)

private theorem rectRow_mul_integrable (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hp : p ∈ F) (hk : k ∈ F) :
    Integrable (fun z : ℝ × ℝ => rectRow A G U p z.1 z.2 * rectRow A G U k z.1 z.2)
      ((volume.restrict (Ioo a t)).prod (volume.restrict (Ioo t b))) := by
  have ha := hA.integrable_product hp hk
  have hg := hG.integrable_product hp hk
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hA.ordered,IntegrableOn] at ha
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hG.ordered,IntegrableOn] at hg
  simp_rw [row_mul]
  exact (ha.mul_prod hg).div_const _

private theorem region_integrable (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (j : ℕ) {f : ℝ × ℝ → ℝ}
    (hi : Integrable f ((volume.restrict (Ioo a t)).prod (volume.restrict (Ioo t b)))) :
    Integrable (fun z : ℝ × ℝ => regionGate F A G j z.1 z.2 * f z)
      ((volume.restrict (Ioo a t)).prod (volume.restrict (Ioo t b))) :=
  gate_integrable Prod.fst Prod.snd
    (fun _ hp => (hA.measurable_rate hp).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst)
    (fun _ hp => (hG.measurable_rate hp).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd) j hi

theorem regionOuter_integrable (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (j : ℕ) (hp : p ∈ F) (hk : k ∈ F) :
    IntervalIntegrable (fun s => ∫ y in t..b, regionGate F A G j s y *
      (rectRow A G U p s y * rectRow A G U k s y)) volume a t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hA.ordered]
  simp_rw [intervalIntegral.integral_of_le hG.ordered,integral_Ioc_eq_integral_Ioo]
  exact (region_integrable hA hG j (rectRow_mul_integrable hA hG hp hk)).integral_prod_left

private theorem gate_square_le (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (j : ℕ) {s y : ℝ} (hs : s ∈ Ioo a t) (hy : y ∈ Ioo t b) :
    (rectSum F A G U s y)^2 ≤ regionGate F A G j s y * (rectSum F A G U s y)^2 +
      2 * (j:ℝ) * ∑ p ∈ F, (rectRow A G U p s y)^2 := by
  let S := F.filter fun p => 0 < A p s ∧ 0 < G p y
  unfold regionGate
  split
  · rw [one_mul]
    exact le_add_of_nonneg_right (by positivity)
  next few =>
    rw [zero_mul,zero_add]
    have eq : (∑ p ∈ S, rectRow A G U p s y) = rectSum F A G U s y := by
      refine Finset.sum_filter_of_ne fun p hp ne => ?_
      constructor
      · exact (hA.nonneg p hp s hs).lt_of_ne (fun h => ne (by simp [rectRow,← h]))
      · exact (hG.nonneg p hp y hy).lt_of_ne (fun h => ne (by simp [rectRow,← h]))
    rw [← eq]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun p => rectRow A G U p s y)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
    have small : (S.card : ℝ) ≤ 2 * j := by exact_mod_cast le_of_not_gt few
    exact cs.trans (mul_le_mul small
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-- Each squared row costs at most its later diagonal entry. -/
private theorem row_diagonal_le (hA : RectRates F A U a t)
    (hU : ∀ p ∈ F, 0 < U p) (hp : p ∈ F) :
    (∫ z : ℝ × ℝ, (rectRow A G U p z.1 z.2)^2
      ∂(volume.restrict (Ioo a t)).prod (volume.restrict (Ioo t b))) ≤
      ∫ y in Ioo t b, (G p y)^2 := by
  have cap := hA.bound p hp
  rw [intervalIntegral.integral_of_le hA.ordered,integral_Ioc_eq_integral_Ioo] at cap
  simp only [rectRow,div_pow,mul_pow]
  rw [integral_div,integral_prod_mul (fun s => (A p s)^2) (fun y => (G p y)^2),
    div_le_iff₀ (sq_pos_of_pos (hU p hp)),mul_comm _ ((U p)^2)]
  exact mul_le_mul_of_nonneg_right cap (integral_nonneg fun _ => sq_nonneg _)

/-- The dates with at most 2j active rows cost at most 2j copies of
the later diagonal. All other dates stay in the iterated integral. -/
theorem rectMass_le_region (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (j : ℕ) :
    rectMass F A G U a t b ≤
      (∫ s in a..t, ∫ y in t..b, regionGate F A G j s y * (rectSum F A G U s y)^2) +
      2 * (j:ℝ) * ∫ y in t..b, ∑ p ∈ F, (G p y)^2 := by
  let μ := (volume.restrict (Ioo a t)).prod (volume.restrict (Ioo t b))
  let Q (z : ℝ × ℝ) := (rectSum F A G U z.1 z.2)^2
  let D (p : Lattice) (z : ℝ × ℝ) := (rectRow A G U p z.1 z.2)^2
  have iq : Integrable Q μ := by
    simp only [Q,rectSum,sq,Finset.sum_mul_sum]
    exact integrable_finsetSum F fun _ hp =>
      integrable_finsetSum F fun _ hk => rectRow_mul_integrable hA hG hp hk
  have idg (p) (hp : p ∈ F) : Integrable (D p) μ := by
    simp only [D,sq]
    exact rectRow_mul_integrable hA hG hp hp
  have ir := region_integrable hA hG j iq
  have ip := (integrable_finsetSum F idg).const_mul (2 * (j:ℝ))
  have cap := integral_mono_ae iq (ir.add ip) (by
    unfold μ
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    exact gate_square_le hA hG j hz.1 hz.2)
  simp only [Pi.add_apply,μ] at cap
  rw [integral_add ir ip,integral_const_mul,integral_finsetSum F idg,
    integral_prod _ iq,integral_prod _ ir] at cap
  rw [intervalIntegral.integral_finsetSum hG.integrable]
  unfold rectMass
  simp_rw [intervalIntegral.integral_of_le hG.ordered,intervalIntegral.integral_of_le hA.ordered,
    integral_Ioc_eq_integral_Ioo]
  exact cap.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ hp => row_diagonal_le hA hU hp) (by positivity)))

end
end APulso.CutFlow
