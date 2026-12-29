import APulso.RelayOrders
import APulso.FourierProducts

/-! Absolute sources from time-dependent selections of Fourier orders.
The allowance tests every finite part. All terms at a fixed output are
summed before taking the square in the source norm. -/

namespace APulso.RelaySource
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot RelayOrders Finset Filter MeasureTheory
open scoped Classical
noncomputable section

/-- The orders at each output may be infinite. A common assignment
of splits as in §1.33.18 gives an assignment on each finite part.
The proof also permits a different assignment on each part. -/
def Admissible (S : Lattice → Set Lattice) (U : ℝ) : Prop :=
  ∀ F : Finset (Lattice × Lattice), (∀ e ∈ F, e.2 ∈ S e.1) → Fits F U

/-- Total length arriving at output k from the selected orders. -/
def d (u : State) (S : Lattice → Set Lattice) (k : Lattice) : ℝ :=
  ∑' q, (S k).indicator (fun q => ‖incoming u k q‖) q

theorem d_sum (u : State) (S : Lattice → Set Lattice) (k : Lattice) :
    HasSum ((S k).indicator (fun q => ‖incoming u k q‖)) (d u S k) :=
  ((incoming_sum u k).summable.norm.indicator (S k)).hasSum

theorem d_nonneg (u : State) (S : Lattice → Set Lattice) (k : Lattice) :
    0 ≤ d u S k :=
  tsum_nonneg (Set.indicator_nonneg fun _ _ => norm_nonneg _)

theorem d_zero (u : State) (S : Lattice → Set Lattice) : d u S 0 = 0 := by
  have zero q : ‖incoming u 0 q‖ = 0 := by
    refine le_antisymm ((ReturnQuota.at_output u 0 q).trans_eq ?_) (norm_nonneg _)
    simp [length, vector]
  simp [d, Set.indicator_apply, zero]

/-- Only membership in the selection needs measurability in date.
The finite assignments used to bound it may vary arbitrarily. -/
theorem d_measurable {u : ℝ → State} {f : ℝ → Coeffs} {s t : ℝ}
    {S : ℝ → Lattice → Set Lattice}
    (h : Arc u f s t) (meas : ∀ k q, MeasurableSet {r | q ∈ S r k}) (k : Lattice) :
    AEStronglyMeasurable (fun r => d (u r) (S r) k) (volume.restrict (Set.Icc s t)) := by
  apply AEStronglyMeasurable.tsum (f := fun q r =>
    (S r k).indicator (fun a => ‖incoming (u r) k a‖) q)
  intro q
  have c := (FourierProducts.incoming_cont h k q).norm
  exact ((c.aemeasurable measurableSet_Icc).indicator (meas k q)).aestronglyMeasurable

/-- It suffices that each transported row q serve just one output.
The hypothesis applies separately at each date. -/
theorem one_output (S : Lattice → Set Lattice)
    (unique : ∀ k k' q, q ∈ S k → q ∈ S k' → k = k') : Admissible S 1 := by
  intro F hf
  refine ⟨fun _ => 2, ?_⟩
  intro i v
  let R := F.filter (fun e => (2 : Fin 3) = i ∧ key i e = v)
  have card : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨fa,rfl,av⟩ := mem_filter.mp ha
    obtain ⟨fb,_,bv⟩ := mem_filter.mp hb
    have eq : a.2 = b.2 := av.trans bv.symm
    exact Prod.ext (unique _ _ a.2 (hf a fa) (eq.symm ▸ hf b fb)) eq
  have small (e : Order) : (longest e)⁻¹ ≤ 1 := by
    by_cases hk : e.1 = 0
    · by_cases hq : e.2 = 0
      · simp [longest, hk, hq, show length 0 = 0 by simp [length, vector]]
      exact inv_le_one_of_one_le₀ ((frequency_gap hq).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    exact inv_le_one_of_one_le₀ ((frequency_gap hk).trans (le_max_left _ _))
  refine (sum_le_card_nsmul R (fun e => (longest e)⁻¹) 1 (fun e _ => small e)).trans ?_
  rw [nsmul_eq_mul, mul_one, mul_one]
  exact_mod_cast (show R.card ≤ 2 from card.trans (by decide))

/-- Count one representative per unordered split. Its charge at a
given key is tested on every finite set of representatives paying there.
For both orders, keep the same charged key on the reverse order.
The output is fixed and the two input positions trade places. -/
theorem of_representatives (S : Lattice → Set Lattice) {U : ℝ}
    (P : Set Order) (a : Order → Fin 3)
    (cover : ∀ k q, q ∈ S k → (k,q) ∈ P ∨ (k,k-q) ∈ P)
    (cap : ∀ i v (G : Finset Order), (∀ e ∈ G, e ∈ P ∧ a e = i ∧ key i e = v) →
      (∑ e ∈ G, (longest e)⁻¹) ≤ U) : Admissible S U := by
  intro F hf
  let rev (e : Order) : Order := (e.1, e.1-e.2)
  let flip (i : Fin 3) : Fin 3 := if i = 0 then 0 else if i = 1 then 2 else 1
  have undo : Function.Involutive rev := fun e => by simp [rev]
  have twice : Function.Involutive flip := by intro i; fin_cases i <;> rfl
  have same (i : Fin 3) (e : Order) : key (flip i) (rev e) = key i e := by
    fin_cases i <;> simp [flip, rev, key]
  let pay (e : Order) := if e ∈ P then a e else flip (a (rev e))
  refine ⟨pay, ?_⟩
  intro i v
  let T := F.filter (fun e => pay e = i ∧ key i e = v)
  rw [← sum_filter_add_sum_filter_not T (· ∈ P), two_mul]
  apply add_le_add
  · apply cap i v
    intro e he
    obtain ⟨ht,hp⟩ := mem_filter.mp he
    have h := (mem_filter.mp ht).2
    exact ⟨hp, by simpa [pay, hp] using h.1, h.2⟩
  · let B := T.filter (· ∉ P)
    have c : (∑ e ∈ B.image rev, (longest e)⁻¹) ≤ U := by
      apply cap (flip i) v
      intro e he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      obtain ⟨ht,hp⟩ := mem_filter.mp hb
      obtain ⟨hF,hpay,hv⟩ := mem_filter.mp ht
      have eq : flip (a (rev b)) = i := by simpa [pay, hp] using hpay
      exact ⟨(cover _ _ (hf b hF)).resolve_left hp,
        by rw [← eq, twice], (same i b).trans hv⟩
    rw [sum_image undo.injective.injOn] at c
    refine le_trans ?_ c
    apply le_of_eq
    exact sum_congr rfl fun e _ => by simp [rev, longest, max_comm]

private theorem partial_cost (u : State) (S : Lattice → Set Lattice) {U : ℝ}
    (hU : 0 ≤ U) (sel : Admissible S U) (R T : Finset Lattice) :
    (∑ k ∈ R, (∑ q ∈ T, (S k).indicator (fun q => ‖incoming u k q‖) q)^2 / length k)
      ≤ 36 * U * energy u * slopeSize u := by
  let F := (R ×ˢ T).filter (fun e => e.2 ∈ S e.1)
  let b k := ∑ q ∈ T, (S k).indicator (fun q => ‖incoming u k q‖) q
  let y k := b k / length k ^ 2
  have fit := sel F fun _ he => (mem_filter.mp he).2
  have sub : F.image Prod.fst ⊆ R := by
    intro k hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    exact (mem_product.mp (mem_filter.mp he).1).1
  have hz : (∑ k ∈ F.image Prod.fst, length k ^ 3 * y k ^ 2) ≤
      ∑ k ∈ R, b k ^ 2 / length k := by
    refine (sum_le_sum_of_subset_of_nonneg sub
      (fun k _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))).trans_eq ?_
    apply sum_congr rfl
    intro k _
    unfold y
    by_cases h : length k = 0
    · simp [h]
    field_simp
    exact mul_comm _ _
  have select : (∑ e ∈ F, length e.1 * y e.1 * ‖incoming u e.1 e.2‖) =
      ∑ k ∈ R, b k ^ 2 / length k := by
    unfold F
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro k _
    calc
      _ = length k * y k * b k := by
        simp only [b, mul_sum, Set.indicator_apply, mul_ite, mul_zero]
      _ = _ := by
        unfold y
        by_cases h : length k = 0
        · simp [h]
        field_simp
  apply RelayReuse.dual hU (energy_nn u) (show 0 ≤ slopeSize u from sq_nonneg _)
  exact select.symm.le.trans (tested u F y hU fit hz)

/-- The actual selected lengths satisfy the source estimate in
§1.33.18. No finiteness hypothesis on any one row is required. -/
theorem source_cost (u : State) (S : Lattice → Set Lattice) {U : ℝ}
    (hU : 0 ≤ U) (sel : Admissible S U) (R : Finset Lattice) :
    (∑ k ∈ R, d u S k ^ 2 / length k) ≤ 36 * U * energy u * slopeSize u := by
  have lim (k : Lattice) :
      Tendsto (fun T : Finset Lattice =>
        (∑ q ∈ T, (S k).indicator (fun q => ‖incoming u k q‖) q)^2 / length k)
        atTop (nhds (d u S k ^ 2 / length k)) :=
    ((d_sum u S k).pow 2).div_const _
  exact le_of_tendsto (tendsto_finsetSum R fun k _ => lim k)
    (Eventually.of_forall (partial_cost u S hU sel R))

theorem source_series (u : State) (S : Lattice → Set Lattice) {U : ℝ}
    (hU : 0 ≤ U) (sel : Admissible S U) :
    Summable (fun k => d u S k ^ 2 / length k) ∧
      (∑' k, d u S k ^ 2 / length k) ≤ 36 * U * energy u * slopeSize u := by
  have nn (k) : 0 ≤ d u S k ^ 2 / length k := div_nonneg (sq_nonneg _) (norm_nonneg _)
  exact ⟨summable_of_sum_le nn (source_cost u S hU sel),
    Real.tsum_le_of_sum_le nn (source_cost u S hU sel)⟩

end
end APulso.RelaySource
