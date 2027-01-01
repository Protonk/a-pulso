import APulso.CompanyExterior

/-! Several subgroups can report receipts or exports during overlapping
intervals. Measure how much of each row is claimed at each date. Compare
the two families through one prior cover for the whole company. -/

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

private theorem report_integrable (run : Run u g s T) (allow : Allowance C) (factor : 1 ≤ A)
    (sa : s ≤ a) (ab : a ≤ b) (bt : b < T)
    {α : ℝ → ℝ} (meas : Measurable α) (unit : ∀ q ∈ Ioo a b, α q ∈ Icc (0:ℝ) 1)
    (W : ℝ → Lattice → Finset Lattice) (size : ∀ q ∈ Ioo a b, ∀ i ∈ F, (W q i).card ≤ k)
    (lists : ∀ i ∈ F, ∀ p, MeasurableSet {q : Ioo a b | p ∈ W q i}) :
    IntervalIntegrable (fun q => α q * exteriorReceipt C A F (W q) (u q)) volume a b ∧
    IntervalIntegrable (fun q => α q * max (-exteriorReceipt C A F (W q) (u q)) 0) volume a b := by
  have int := exteriorReceipt_integrable run allow factor sa ab bt W size lists
  have bound : ∀ᵐ q ∂volume.restrict (Ioo a b), ‖α q‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq
    rw [Real.norm_of_nonneg (unit q hq).1]
    exact (unit q hq).2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ab] at int
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ab,intervalIntegrable_iff_integrableOn_Ioo_of_le ab]
  exact ⟨int.bdd_mul meas.aestronglyMeasurable bound,
    int.neg.pos_part.bdd_mul meas.aestronglyMeasurable bound⟩

/-- Earlier, include each row exactly once, keeping the sign of each
subgroup's net receipt. Internal work cancels in the full table and
the weighted omissions cost at most one charge per row. -/
theorem coverReceipt_le_reports (allow : Allowance C) (factor : 1 ≤ A) (u g : ℝ → State) (q : ℝ)
    (sub : ∀ j ∈ J, G j ⊆ F) (α : ι → ℝ) (nn : ∀ j ∈ J, 0 ≤ α j)
    (used : ∀ i ∈ F, rowUse J G α i = 1)
    (W : ι → Lattice → Finset Lattice) (size : ∀ j ∈ J, ∀ i ∈ G j, (W j i).card ≤ k) :
    coverReceipt u g (fun i t => historyCost C A k (u t) i) F q ≤
      ∑ j ∈ J, α j * exteriorReceipt C A (G j) (W j) (u q) := by
  let w := fun i => rowRate u g q i - |2 * inner ℝ ((u q).val i) ((g q).val i)| -
    historyCost C A k (u q) i
  refine le_trans (b := ∑ j ∈ J, α j * ∑ i ∈ G j, w i) ?_ (Finset.sum_le_sum ?_)
  · rw [rowUse_sum sub α w]
    exact Finset.sum_le_sum fun i hi => by rw [used i hi,one_mul]
  · exact fun j hj => mul_le_mul_of_nonneg_left
      (coverReceipt_le_exterior allow factor u g q (W j) (size j hj)) (nn j hj)

/-- The earlier reports may use a different family of groups, weights
and omissions from any chosen on the giving interval. -/
theorem coverReceipt_integral_le_reports (run : Run u g s T) (allow : Allowance C) (factor : 1 ≤ A)
    (sa : s ≤ a) (ab : a ≤ b) (bt : b < T) (sub : ∀ j ∈ J, G j ⊆ F)
    (α : ι → ℝ → ℝ) (meas : ∀ j ∈ J, Measurable (α j))
    (unit : ∀ q ∈ Ioo a b, ∀ j ∈ J, α j q ∈ Icc (0:ℝ) 1)
    (used : ∀ q ∈ Ioo a b, ∀ i ∈ F, rowUse J G (fun j => α j q) i = 1)
    (W : ι → ℝ → Lattice → Finset Lattice)
    (size : ∀ j ∈ J, ∀ q ∈ Ioo a b, ∀ i ∈ G j, (W j q i).card ≤ k)
    (lists : ∀ j ∈ J, ∀ i ∈ G j, ∀ p, MeasurableSet {q : Ioo a b | p ∈ W j q i}) :
    (∫ q in a..b, coverReceipt u g (fun i t => historyCost C A k (u t) i) F q) ≤
      ∑ j ∈ J, ∫ q in a..b, α j q * exteriorReceipt C A (G j) (W j q) (u q) := by
  have each (j) (hj : j ∈ J) := (report_integrable run allow factor sa ab bt
    (meas j hj) (fun q hq => unit q hq j hj) (W j) (size j hj) (lists j hj)).1
  rw [← intervalIntegral.integral_finsetSum each]
  refine intervalIntegral.integral_mono_on_of_le_Ioo ab
    ((coverReceipt_cont run (historyCost_error run allow factor k) sa ab bt F).intervalIntegrable_of_Icc ab)
    ?_ fun q hq => ?_
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum J each
  · exact coverReceipt_le_reports allow factor u g q sub (fun j => α j q)
      (fun j hj => (unit q hq j hj).1) (used q hq) (fun j => W j q) (fun j hj => size j hj q hq)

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
  have each (j) (hj : j ∈ J) := (report_integrable run allow factor sa ab bt
    (meas j hj) (fun q hq => unit q hq j hj) (W j) (size j hj) (lists j hj)).2
  rw [← intervalIntegral.integral_finsetSum each]
  refine intervalIntegral.integral_mono_on_of_le_Ioo ab ?_
    ((coverDemand_cont run (historyCost_error run allow factor k) sa ab bt F).intervalIntegrable_of_Icc ab)
    fun q hq => ?_
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum J each
  · exact claims_le_demand allow factor u q (giving q hq) sub (fun j => α j q)
      (fun j hj => (unit q hq j hj).1) (used q hq) (fun j => W j q) (fun j hj => size j hj q hq)

end
end APulso.CutFlow
