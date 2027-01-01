import APulso.CompanyExterior

/-! Several subgroups can report exports during overlapping intervals.
Measure how much of each row is claimed at that date. Compare all
reports to one demand for the whole company. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

variable {ι : Type*} {J : Finset ι} {F : Finset Lattice} {G : ι → Finset Lattice}
  {u g : ℝ → State} {s T a b A : ℝ} {C : Lattice → ℝ} {k : ℕ}

/-- Count appearances with their weights, including repeated identical groups. -/
def rowUse (J : Finset ι) (G : ι → Finset Lattice) (α : ι → ℝ) (i : Lattice) : ℝ :=
  ∑ j ∈ J, if i ∈ G j then α j else 0

/-- This identity also applies to signed receipts. Underuse need not
reduce the sum when some rows have negative receipts. -/
theorem rowUse_sum (sub : ∀ j ∈ J, G j ⊆ F) (α : ι → ℝ) (w : Lattice → ℝ) :
    (∑ j ∈ J, α j * ∑ i ∈ G j, w i) = ∑ i ∈ F, rowUse J G α i * w i := by
  simp only [rowUse,Finset.sum_mul]
  rw [Finset.sum_comm (s := F)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have eq : F.filter (· ∈ G j) = G j :=
    (Finset.filter_mem_eq_inter ..).trans (Finset.inter_eq_right.mpr (sub j hj))
  simp only [ite_mul,zero_mul,← Finset.sum_filter,eq,Finset.mul_sum]

/-- Each subgroup may keep a different table. Charge positive net
exports, even if some of the other reports would have the opposite sign. -/
theorem claims_le_demand (allow : Allowance C) (factor : 1 ≤ A) (u : ℝ → State) (q : ℝ)
    (giving : ∀ i ∈ F, LineWork.work (u q) i ≤ 0) (sub : ∀ j ∈ J, G j ⊆ F)
    (α : ι → ℝ) (nn : ∀ j ∈ J, 0 ≤ α j) (used : ∀ i ∈ F, rowUse J G α i ≤ 1)
    (W : ι → Lattice → Finset Lattice) (size : ∀ j ∈ J, ∀ i ∈ G j, (W j i).card ≤ k) :
    (∑ j ∈ J, α j * max (-exteriorReceipt C A (G j) (W j) (u q)) 0) ≤
      coverDemand u (fun i t => historyCost C A k (u t) i) F q := by
  let w := fun i => -LineWork.work (u q) i + historyCost C A k (u q) i
  have pos (i) (hi : i ∈ F) : 0 ≤ w i :=
    add_nonneg (neg_nonneg.mpr (giving i hi)) (historyCost_nn allow factor k _ i)
  refine le_trans (b := ∑ j ∈ J, α j * ∑ i ∈ G j, w i) (Finset.sum_le_sum ?_) ?_
  · intro j hj
    exact mul_le_mul_of_nonneg_left (max_le
      (exterior_export_le_coverDemand allow factor u q (W j) (size j hj))
      (Finset.sum_nonneg fun i hi => pos i (sub j hj hi))) (nn j hj)
  · rw [rowUse_sum sub α w]
    exact Finset.sum_le_sum fun i hi => mul_le_of_le_one_left (pos i hi) (used i hi)

/-- On any part of the giving interval, allocate up to one unit per
row and date. Zero weights can turn a report off for part of the time.
The right hand side is exactly the amount paid by a single prior cover. -/
theorem claims_integral_le_demand (run : Run u g s T) (allow : Allowance C) (factor : 1 ≤ A)
    (sa : s ≤ a) (ab : a ≤ b) (bt : b < T)
    (giving : ∀ q ∈ Ioo a b, ∀ i ∈ F, LineWork.work (u q) i ≤ 0) (sub : ∀ j ∈ J, G j ⊆ F)
    (α : ι → ℝ → ℝ) (meas : ∀ j ∈ J, Measurable (α j))
    (unit : ∀ q ∈ Ioo a b, ∀ j ∈ J, α j q ∈ Icc (0:ℝ) 1)
    (used : ∀ q ∈ Ioo a b, ∀ i ∈ F, rowUse J G (fun j => α j q) i ≤ 1)
    (W : ι → ℝ → Lattice → Finset Lattice)
    (size : ∀ j ∈ J, ∀ q ∈ Ioo a b, ∀ i ∈ G j, (W j q i).card ≤ k)
    (lists : ∀ j ∈ J, ∀ i ∈ G j, ∀ p, MeasurableSet {q : Ioo a b | p ∈ W j q i}) :
    (∑ j ∈ J, ∫ q in a..b, α j q * max (-exteriorReceipt C A (G j) (W j q) (u q)) 0) ≤
      ∫ q in a..b, coverDemand u (fun i t => historyCost C A k (u t) i) F q := by
  have each (j) (hj : j ∈ J) : IntervalIntegrable
      (fun q => α j q * max (-exteriorReceipt C A (G j) (W j q) (u q)) 0) volume a b := by
    have int := exteriorReceipt_integrable run allow factor sa ab bt (W j) (size j hj) (lists j hj)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ab] at int ⊢
    refine int.neg.pos_part.bdd_mul (c := 1) (meas j hj).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq
    rw [Real.norm_of_nonneg (unit q hq j hj).1]
    exact (unit q hq j hj).2
  rw [← intervalIntegral.integral_finsetSum each]
  refine intervalIntegral.integral_mono_on_of_le_Ioo ab ?_
    ((coverDemand_cont run (historyCost_error run allow factor k) sa ab bt F).intervalIntegrable_of_Icc ab)
    fun q hq => ?_
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum J each
  · exact claims_le_demand allow factor u q (giving q hq) sub (fun j => α j q)
      (fun j hj => (unit q hq j hj).1) (used q hq) (fun j => W j q) (fun j hj => size j hj q hq)

end
end APulso.CutFlow
