import APulso.RelayCost
import APulso.SupplyEnergy

/-! Bounds on a compact attained prefix, before estimating costs
uniformly over prefixes. The constant dominating the rows may depend
on this prefix and the number of iterations. -/

namespace APulso.RelayArray
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

abbrev Arr := ℝ → Lattice → ℝ

def field (u : ℝ → State) : Arr := fun t k => ‖(u t).val k‖

structure Controlled (u : ℝ → State) (s b : ℝ) (y : Arr) : Prop where
  nn : ∀ t ∈ Icc s b, ∀ k, 0 ≤ y t k
  dom : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s b, ∀ k, y t k ≤ C * ‖(u t).val k‖
  meas : ∀ k, AEStronglyMeasurable (fun r => y r k) (volume.restrict (Icc s b))

structure Weight (q : Lattice → ℝ) : Prop where
  nn : ∀ k, 0 ≤ q k
  zero : q 0 = 0
  le : ∀ k, q k ≤ length k

def mid (q : Lattice → ℝ) (k : Lattice) := q k * length k

def top (q : Lattice → ℝ) (k : Lattice) := q k * length k ^ 2

def mass (q : Lattice → ℝ) (y : Arr) (t : ℝ) := ∑' k, q k * y t k ^ 2

def weak (k : Lattice) : ℝ := (length k ^ 2)⁻¹

open scoped Topology
open RelayRoots

structure Size (q : Lattice → ℝ) : Prop where
  nn : ∀ k, 0 ≤ q k
  le : ∀ k, q k ≤ length k ^ 3

variable {s b s' b' t : ℝ} {u : ℝ → State} {f : ℝ → Coeffs}
  {q : Lattice → ℝ} {y z : Arr}

theorem controlled_field (arc : Arc u f s b) : Controlled u s b (field u) :=
  ⟨fun _ _ _ => norm_nonneg _, ⟨1, zero_le_one, fun _ _ _ => (one_mul _).symm.le⟩,
    fun k => (OutputMass.row_cont arc.regular k).norm.aestronglyMeasurable measurableSet_Icc⟩

theorem Controlled.add (cy : Controlled u s b y) (cz : Controlled u s b z) :
    Controlled u s b (y+z) := by
  obtain ⟨C,hc,h⟩ := cy.dom
  obtain ⟨D,hd,g⟩ := cz.dom
  exact ⟨fun t ht k => add_nonneg (cy.nn t ht k) (cz.nn t ht k),
    ⟨C+D, add_nonneg hc hd, fun t ht k => (add_le_add (h t ht k) (g t ht k)).trans_eq
      (add_mul ..).symm⟩,fun k => (cy.meas k).add (cz.meas k)⟩

theorem Controlled.zero (cy : Controlled u s b y) (ht : t ∈ Icc s b) : y t 0 = 0 := by
  obtain ⟨_,_,h⟩ := cy.dom
  exact le_antisymm (by simpa [(u t).property.1.1] using h t ht 0) (cy.nn t ht 0)

theorem Controlled.restrict (cy : Controlled u s b y) (hs : s ≤ s') (hb : b' ≤ b) :
    Controlled u s' b' y := by
  have sub := Icc_subset_Icc hs hb
  obtain ⟨C,hc,h⟩ := cy.dom
  exact ⟨fun t ht => cy.nn t (sub ht), ⟨C,hc,fun t ht => h t (sub ht)⟩,
    fun k => (cy.meas k).mono_measure (Measure.restrict_mono sub le_rfl)⟩

theorem weak_weight : Weight weak := by
  refine ⟨fun _ => inv_nonneg.mpr (sq_nonneg _), by simp [weak,length,vector],?_⟩
  intro k
  by_cases hk : k = 0
  · unfold weak; rw [hk, show length (0 : Lattice) = 0 by simp [length,vector]]; simp
  exact (inv_le_one_of_one_le₀ (one_le_pow₀ (frequency_gap hk))).trans (frequency_gap hk)

theorem strong_weight : Weight length :=
  ⟨fun _ => norm_nonneg _,by simp [length,vector],fun _ => le_rfl⟩

theorem Weight.base (w : Weight q) : Size q := by
  refine ⟨w.nn,fun k => (w.le k).trans ?_⟩
  by_cases hk : k = 0
  · rw [hk, show length (0 : Lattice) = 0 by simp [length,vector]]; simp
  exact le_self_pow₀ (frequency_gap hk) (by decide)

theorem Weight.half (w : Weight q) : Size (mid q) := by
  refine ⟨fun k => mul_nonneg (w.nn k) (norm_nonneg _),fun k => ?_⟩
  refine (mul_le_mul_of_nonneg_right (w.le k) (show 0 ≤ length k from norm_nonneg _)).trans ?_
  by_cases hk : k = 0
  · rw [hk, show length (0 : Lattice) = 0 by simp [length,vector]]; simp
  rw [← sq]
  exact pow_le_pow_right₀ (frequency_gap hk) (by decide)

theorem Weight.full (w : Weight q) : Size (top q) :=
  ⟨fun k => mul_nonneg (w.nn k) (sq_nonneg _),fun k =>
    (mul_le_mul_of_nonneg_right (w.le k) (sq_nonneg _)).trans_eq (by ring)⟩

theorem mass_nn (w : Size q) (y : Arr) (t : ℝ) : 0 ≤ mass q y t :=
  tsum_nonneg fun k => mul_nonneg (w.nn k) (sq_nonneg _)

private theorem row_le (cy : Controlled u s b y) (w : Size q) {C : ℝ}
    (h : ∀ t ∈ Icc s b, ∀ k, y t k ≤ C * ‖(u t).val k‖) (ht : t ∈ Icc s b) (k : Lattice) :
    q k * y t k ^ 2 ≤ C^2 * (length k ^ 3 * ‖(u t).val k‖ ^ 2) :=
  (mul_le_mul (w.le k) (pow_le_pow_left₀ (cy.nn t ht k) (h t ht k) 2)
    (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)

theorem Controlled.sum (cy : Controlled u s b y) (w : Size q) (ht : t ∈ Icc s b) :
    HasSum (fun k => q k * y t k ^ 2) (mass q y t) := by
  obtain ⟨C,_,h⟩ := cy.dom
  exact (Summable.of_nonneg_of_le (fun k => mul_nonneg (w.nn k) (sq_nonneg _))
    (row_le cy w h ht) ((Z_sum (u t)).mul_left (C^2)).summable).hasSum

theorem Controlled.majorant (cy : Controlled u s b y) (arc : Arc u f s b) (w : Size q) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc s b) ∧ ∀ t ∈ Icc s b, mass q y t ≤ g t := by
  obtain ⟨C,_,h⟩ := cy.dom
  exact ⟨_, (RelayOpen.Z_cont arc).const_mul (C ^ 2),fun t ht =>
    hasSum_le (row_le cy w h ht) (cy.sum w ht) ((Z_sum (u t)).mul_left (C^2))⟩

theorem Controlled.meas_mass (cy : Controlled u s b y) (q : Lattice → ℝ) :
    AEStronglyMeasurable (mass q y) (volume.restrict (Icc s b)) := by
  apply AEStronglyMeasurable.tsum (f := fun k t => q k * y t k ^ 2)
  exact fun k => aestronglyMeasurable_const.mul ((cy.meas k).pow 2)

theorem Controlled.integrable (cy : Controlled u s b y) (arc : Arc u f s b)
    (sb : s ≤ b) (w : Size q) : IntervalIntegrable (mass q y) volume s b := by
  obtain ⟨g,cg,le⟩ := cy.majorant arc w
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le sb]
  apply (cg.integrableOn_compact isCompact_Icc (μ := volume)).mono' (cy.meas_mass q)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (mass_nn w y t)]
  exact le t ht

theorem Controlled.square (cy : Controlled u s b y) (arc : Arc u f s b)
    (sb : s ≤ b) (w : Size q) :
    IntervalIntegrable (fun t => mass q y t ^ 2) volume s b := by
  obtain ⟨g,cg,le⟩ := cy.majorant arc w
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le sb]
  apply ((cg.pow 2).integrableOn_compact isCompact_Icc (μ := volume)).mono' ((cy.meas_mass q).pow 2)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖mass q y t ^ 2‖ ≤ g t ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (mass_nn w y t) (le t ht) 2

theorem Controlled.interpolate (cy : Controlled u s b y) (w : Weight q) (ht : t ∈ Icc s b) :
    mass (mid q) y t ^ 2 ≤ mass q y t * mass (top q) y t := by
  have lim (p : Lattice → ℝ) (a : Size p) :
      Tendsto (fun S : Finset Lattice => ∑ k ∈ S, p k * y t k ^ 2) atTop (𝓝 (mass p y t)) :=
    cy.sum a ht
  refine le_of_tendsto_of_tendsto ((lim _ w.half).pow 2) ((lim _ w.base).mul (lim _ w.full))
    (Eventually.of_forall fun S => ?_)
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun k _ => mul_nonneg (w.nn k) (sq_nonneg _)
  · exact fun k _ => mul_nonneg (w.full.nn k) (sq_nonneg _)
  · intro k _
    unfold top mid
    exact le_of_eq (by ring)

theorem Controlled.partial_le (cy : Controlled u s b y) (w : Size q) (ht : t ∈ Icc s b)
    (S : Finset Lattice) : (∑ k ∈ S, q k * y t k ^ 2) ≤ mass q y t :=
  ((cy.sum w ht).summable.sum_le_tsum S fun k _ => mul_nonneg (w.nn k) (sq_nonneg _)).trans_eq
    (cy.sum w ht).tsum_eq

theorem Controlled.part (cy : Controlled u s b y) (arc : Arc u f s b)
    (sb : s ≤ b) (w : Size q) (S : Finset Lattice) :
    IntervalIntegrable (fun t => ∑ k ∈ S, q k * y t k ^ 2) volume s b := by
  apply (cy.integrable arc sb w).mono_fun'
  · rw [uIoc_of_le sb]
    refine (Finset.aestronglyMeasurable_fun_sum (f := fun k t => q k * y t k ^ 2)
      S (μ := volume.restrict (Icc s b)) ?_).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    exact fun k _ => aestronglyMeasurable_const.mul ((cy.meas k).pow 2)
  · rw [uIoc_of_le sb]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (w.nn k) (sq_nonneg _))]
    exact cy.partial_le w (Ioc_subset_Icc_self ht) S

theorem Controlled.limit (cy : Controlled u s b y) (arc : Arc u f s b)
    (sb : s ≤ b) (w : Size q) :
    Tendsto (fun S : Finset Lattice => ∫ t in s..b, ∑ k ∈ S, q k * y t k ^ 2)
      atTop (𝓝 (∫ t in s..b, mass q y t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (mass q y)
  · rw [uIoc_of_le sb]
    exact Eventually.of_forall fun S => (cy.part arc sb w S).aestronglyMeasurable
  · refine Eventually.of_forall fun S => ?_
    rw [uIoc_of_le sb]
    refine ae_of_all _ fun t ht => ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (w.nn k) (sq_nonneg _))]
    exact cy.partial_le w (Ioc_subset_Icc_self ht) S
  · exact cy.integrable arc sb w
  · rw [uIoc_of_le sb]
    refine ae_of_all _ fun t ht => ?_
    exact cy.sum w (Ioc_subset_Icc_self ht)

end
end APulso.RelayArray
