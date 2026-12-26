import APulso.Budget

/-! A velocity primitive for a projected force. Its increments have
uniformly bounded first Wiener moment and Wiener mass per unit time. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set MeasureTheory
noncomputable section

/-- On the prescribed physical interval, P differentiates to the force
row by row and each of its increments satisfies two Fourier bounds. -/
structure Input (f : ℝ → Coeffs) (P : ℝ → State) (H F : ℝ) : Prop where
  regular : ContinuousOn (fun t => hilbert3 (P t)) (Icc 0 H)
  deriv : ∀ t ∈ Ico 0 H, ∀ k, HasDerivWithinAt (fun s => (P s).val k) (f t k) (Ici t) t
  nonneg : 0 ≤ F
  bound : ∀ s t, 0 ≤ s → s ≤ t → t ≤ H → plusOne ((P t).val - (P s).val) ≤ F * (t - s)
  mass : ∀ s t, 0 ≤ s → s ≤ t → t ≤ H → wiener ((P t).val - (P s).val) ≤ F * (t - s)

def hilbert5 (u : State) : Hilbert := pack 5 u.val u.property.2

namespace Primitive

/-- The closed real Hilbert subspace enforces mean zero, Fourier reality,
and transversality. Here its coordinates carry five powers of frequency. -/
def encode (u : State) : MildState.State :=
  ⟨hilbert5 u, MildState.even_weight (fun k => length k ^ 5)
    (fun k => by rw [MildState.length_neg]) u.property.1⟩

def read (k : Lattice) : MildState.State →L[ℝ] CVec :=
  (length k ^ 5)⁻¹ • MildEquation.evaluation k

theorem read_encode (u : State) (k : Lattice) : read k (encode u) = u.val k := by
  change (length k ^ 5)⁻¹ • (length k ^ 5 • u.val k) = _
  by_cases h : k = 0
  · simp [h, u.property.1.1]
  exact inv_smul_smul₀ (pow_ne_zero _ (zero_lt_one.trans_le (frequency_gap h)).ne') _

private theorem weighted_read (z : MildState.State) (k : Lattice) :
    weighted 5 (fun l => read l z) k = z.val k := by
  change length k ^ 5 • ((length k ^ 5)⁻¹ • z.val k) = _
  by_cases h : k = 0
  · have zero : z.val 0 = 0 := z.property.1
    simp [h, zero]
  exact smul_inv_smul₀ (pow_ne_zero _ (zero_lt_one.trans_le (frequency_gap h)).ne') _

def decode (z : MildState.State) : State := by
  refine ⟨fun k => read k z, MildState.even_weight (fun k => (length k ^ 5)⁻¹)
    (fun k => by rw [MildState.length_neg]) z.property, ?_⟩
  have sum := (lp.memℓp z.val).summable (by norm_num : 0 < (2:ENNReal).toReal)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at sum
  apply sum.congr
  intro k
  rw [← norm_weighted, weighted_read]

theorem decode_hilbert5 (z : MildState.State) : hilbert5 (decode z) = z.val := by
  apply lp.ext
  funext k
  exact weighted_read z k

theorem lower5 (u : State) : lowerOperator 2 (hilbert5 u) = hilbert3 u := by
  apply lp.ext
  funext k
  change (length k ^ 2)⁻¹ • (length k ^ 5 • u.val k) = length k ^ 3 • u.val k
  by_cases h : k = 0
  · simp [h, u.property.1.1]
  rw [show length k ^ 5 = length k ^ 2 * length k ^ 3 by ring, mul_smul]
  exact inv_smul_smul₀ (pow_ne_zero _ (zero_lt_one.trans_le (frequency_gap h)).ne') _

variable {H : ℝ} {g : ℝ → State}

theorem continuous3 (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) :
    ContinuousOn (fun t => hilbert3 (g t)) (Icc 0 H) :=
  ((lowerOperator 2).continuous.comp_continuousOn cg).congr fun _ _ => (lower5 _).symm

/-- Extend constantly beyond the prescribed interval before integrating.
All time derivatives used below are inside the interval or one-sided. -/
private def extend (g : ℝ → State) (hH : 0 ≤ H) :=
  IccExtend hH (fun t : Icc 0 H => encode (g t))

private theorem extend_cont (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) : Continuous (extend g hH) := by
  apply Continuous.Icc_extend'
  exact (continuousOn_iff_continuous_domRestrict.mp cg).subtype_mk (fun t => (encode (g t)).property)

private theorem read_extend (g : ℝ → State) (hH : 0 ≤ H) {t : ℝ}
    (ht : t ∈ Icc 0 H) (k : Lattice) : read k (extend g hH t) = (g t).val k := by
  rw [extend, IccExtend_of_mem hH _ ht]
  exact read_encode _ _

def path (g : ℝ → State) (hH : 0 ≤ H) (t : ℝ) : State :=
  decode (∫ x in 0..t, extend g hH x)

theorem origin (g : ℝ → State) (hH : 0 ≤ H) : (path g hH 0).val = 0 := by
  funext k
  change read k (∫ x in (0:ℝ)..0, extend g hH x) = 0
  rw [intervalIntegral.integral_same, map_zero]

private theorem derivative (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in 0..s, extend g hH x) (extend g hH t) t := by
  have c := extend_cont hH cg
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem continuous5 (hH : 0 ≤ H) (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) :
    Continuous (fun t => hilbert5 (path g hH t)) := by
  simp only [path, decode_hilbert5]
  exact MildState.space.subtypeL.continuous.comp
    (continuous_iff_continuousAt.mpr (fun t => (derivative hH cg t).continuousAt))

theorem deriv (hH : 0 ≤ H) (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    {t : ℝ} (ht : t ∈ Icc 0 H) (k : Lattice) :
    HasDerivAt (fun s => (path g hH s).val k) ((g t).val k) t := by
  rw [← read_extend g hH ht k]
  exact (read k).hasFDerivAt.comp_hasDerivAt t (derivative hH cg t)

theorem increment (hH : 0 ≤ H) (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) (k : Lattice) :
    (path g hH t).val k - (path g hH s).val k = ∫ x in s..t, (g x).val k := by
  have c := extend_cont hH cg
  change read k (∫ x in 0..t, extend g hH x) - read k (∫ x in 0..s, extend g hH x) = _
  rw [← map_sub, intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _)
    (c.intervalIntegrable _ _), ← (read k).intervalIntegral_comp_comm (c.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hst]
  exact fun _ hx => read_extend g hH (Icc_subset_Icc hs ht hx) k

/-- Sum only a finite set of rows under the integral. The full mass of the
force is an integrable majorant independent of that finite set. -/
private theorem weighted_bound (m : Lattice → ℝ) (nn : ∀ k, 0 ≤ m k)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H)
    (cg : ContinuousOn (fun t => hilbert3 (g t)) (Icc 0 H))
    (sm : ∀ x, Summable (fun k => m k * ‖(g x).val k‖))
    (cm : ContinuousOn (fun x => ∑' k, m k * ‖(g x).val k‖) (Icc 0 H))
    {w : Coeffs} (inc : ∀ k, w k = ∫ x in s..t, (g x).val k) :
    (∑' k, m k * ‖w k‖) ≤ ∫ x in s..t, ∑' k, m k * ‖(g x).val k‖ := by
  let a (k : Lattice) (x : ℝ) := m k * ‖(g x).val k‖
  have ca (k) : ContinuousOn (a k) (Icc s t) :=
    ((coefficient_path g cg k).norm.const_mul (m k)).mono (Icc_subset_Icc hs ht)
  have row (k) : m k * ‖w k‖ ≤ ∫ x in s..t, a k x := by
    unfold a
    rw [inc, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hst) (nn _)
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (nn k) (norm_nonneg _))
  intro S
  apply (Finset.sum_le_sum (fun k (_ : k ∈ S) => row k)).trans
  rw [← intervalIntegral.integral_finsetSum (s := S) (f := a)
      (fun k _ => (ca k).intervalIntegrable_of_Icc hst)]
  apply intervalIntegral.integral_mono_on hst
    ((continuousOn_finsetSum S (fun k _ => ca k)).intervalIntegrable_of_Icc hst)
    ((cm.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst)
  exact fun x _ => (sm x).sum_le_tsum S (fun k _ => mul_nonneg (nn k) (norm_nonneg _))

theorem increment_bounds (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) :
    let w := (path g hH t).val - (path g hH s).val
    minusOne w ≤ (∫ x in s..t, minusOne (g x).val) ∧
      wiener w ≤ (∫ x in s..t, wiener (g x).val) ∧
      plusOne w ≤ ∫ x in s..t, plusOne (g x).val := by
  intro w
  have c := continuous3 cg
  have masses := path_masses c (fun t _ => (g t).property.1.1) (fun _ _ _ => rfl)
  have sums (x : ℝ) := summable_masses (g x).property.1.1
    (lower_order (g x).property.1.1 (by decide : 3 ≤ 5) (g x).property.2)
  have inc (k : Lattice) : w k = ∫ x in s..t, (g x).val k := increment hH cg hs hst ht k
  refine ⟨weighted_bound (fun k => (length k)⁻¹) (fun _ => inv_nonneg.mpr (norm_nonneg _))
      hs hst ht c (fun x => (sums x).1) masses.1 inc, ?_,
    weighted_bound (fun k => length k ^ 1) (fun _ => pow_nonneg (norm_nonneg _) _)
      hs hst ht c (fun x => (sums x).2.2) masses.2.2 inc⟩
  simpa only [one_mul, wiener] using weighted_bound (fun _ => 1) (fun _ => zero_le_one)
    hs hst ht c (fun x => by simpa only [one_mul] using (sums x).2.1)
    (by simpa only [one_mul, wiener] using masses.2.1) inc

private theorem integral_bound {f : ℝ → ℝ} {F s t : ℝ}
    (cf : ContinuousOn f (Icc 0 H)) (hf : ∀ x ∈ Icc 0 H, f x ≤ F)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) : (∫ x in s..t, f x) ≤ F * (t - s) := by
  have sub := Icc_subset_Icc hs ht
  calc
    _ ≤ ∫ _ in s..t, F := intervalIntegral.integral_mono_on hst
      ((cf.mono sub).intervalIntegrable_of_Icc hst) intervalIntegrable_const (fun _ hx => hf _ (sub hx))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

theorem input (hH : 0 ≤ H) (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    {F : ℝ} (hF : 0 ≤ F) (bound : ∀ t ∈ Icc 0 H, plusOne (g t).val ≤ F ∧ wiener (g t).val ≤ F) :
    Input (fun t => (g t).val) (path g hH) H F := by
  have masses := path_masses (continuous3 cg) (fun t _ => (g t).property.1.1) (fun _ _ _ => rfl)
  refine ⟨continuous3 (continuous5 hH cg).continuousOn,
    fun t ht k => (deriv hH cg ⟨ht.1, ht.2.le⟩ k).hasDerivWithinAt, hF, ?_, ?_⟩
  · exact fun s t hs hst ht => (increment_bounds hH cg hs hst ht).2.2.trans
      (integral_bound masses.2.2 (fun x hx => (bound x hx).1) hs hst ht)
  · exact fun s t hs hst ht => (increment_bounds hH cg hs hst ht).2.1.trans
      (integral_bound masses.2.1 (fun x hx => (bound x hx).2) hs hst ht)

/-- Compactness supplies a uniform rate for the canonical primitive. -/
theorem has_input (g : ℝ → State) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) :
    ∃ F : ℝ, Input (fun t => (g t).val) (path g hH) H F := by
  have masses := path_masses (continuous3 cg) (fun t _ => (g t).property.1.1)
    (fun _ _ _ => rfl)
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (masses.2.2.sup masses.2.1)
  have bound (t) (ht : t ∈ Icc 0 H) :
      plusOne (g t).val ≤ max 0 K ∧ wiener (g t).val ≤ max 0 K :=
    sup_le_iff.mp ((hK (mem_image_of_mem _ ht)).trans (le_max_right _ _))
  exact ⟨max 0 K, input hH cg (le_max_left _ _) bound⟩

end Primitive

/-- Every projected H⁵-continuous force admits such an input. Each primitive
increment has negative Wiener mass bounded by the integral of the force's
negative Wiener mass over the same interval. -/
theorem exists_input (g : ℝ → State) {H : ℝ} (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) :
    ∃ (P : ℝ → State) (F : ℝ), Input (fun t => (g t).val) P H F ∧ (P 0).val = 0 ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ H →
        (∀ k, (P t).val k - (P s).val k = ∫ x in s..t, (g x).val k) ∧
        minusOne ((P t).val - (P s).val) ≤ ∫ x in s..t, minusOne (g x).val := by
  obtain ⟨F, hF⟩ := Primitive.has_input g hH cg
  exact ⟨Primitive.path g hH, F, hF, Primitive.origin g hH, fun _ _ hs hst ht =>
      ⟨Primitive.increment hH cg hs hst ht, (Primitive.increment_bounds hH cg hs hst ht).1⟩⟩

end
end APulso
