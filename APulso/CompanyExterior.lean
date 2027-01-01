import APulso.CompanyCover
import APulso.HistoryNet

/-! Cancel the original internal work before applying a different
erasure list at each output. Only omissions on edges crossing the cut
are charged. The lists can also vary measurably with time. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

/-- Net work into F from transported keys outside F. The three keys
must pass the history test and the transported key must avoid the
extra list at its output. -/
def exteriorReceipt (B : Lattice → ℝ) (A : ℝ) (F : Finset Lattice)
    (S : Lattice → Finset Lattice) (v : State) : ℝ :=
  ∑ i ∈ F, keptWork B A v (S i ∪ F) i

private theorem exterior_term (B : Lattice → ℝ) (A : ℝ) (v : State)
    (W F : Finset Lattice) (p i : Lattice) :
    keptEdge B A v (W ∪ F) p i = if p ∈ F then 0 else keptEdge B A v W p i := by
  by_cases h : p ∈ F
  · rw [if_pos h]
    exact if_neg (fun e => e.2 (Finset.mem_union_right _ h))
  rw [if_neg h]
  unfold keptEdge
  split
  · rename_i hit
    exact (if_pos ⟨hit.1,(Finset.notMem_union.mp hit.2).1⟩).symm
  · rename_i miss
    exact (if_neg fun e => miss ⟨e.1,Finset.notMem_union.mpr ⟨e.2,h⟩⟩).symm

theorem exteriorReceipt_eq (B : Lattice → ℝ) (A : ℝ) (F : Finset Lattice)
    (S : Lattice → Finset Lattice) (v : State) :
    exteriorReceipt B A F S v =
      ∑ i ∈ F, ∑' p, if p ∈ F then 0 else keptEdge B A v (S i) p i :=
  Finset.sum_congr rfl fun i _ => tsum_congr fun p => exterior_term B A v (S i) F p i

variable {u g : ℝ → State} {s T x y A : ℝ} {B : Lattice → ℝ} {k : ℕ}
    {F : Finset Lattice}

/-- The internal terms are subtracted at their original values. They
cost no slots on the erasure list, even if the latter is asymmetric. -/
private theorem exterior_row_error (hb : Allowance B) (ha : 1 ≤ A)
    {W : Finset Lattice} (size : W.card ≤ k) (F : Finset Lattice) (v : State) (i : Lattice) :
    |LineWork.work v i - (∑ p ∈ F, edge v p i) - keptWork B A v (W ∪ F) i| ≤
      historyCost B A k v i := by
  have inside : HasSum (fun p => if p ∈ F then edge v p i else 0) (∑ p ∈ F, edge v p i) := by
    simpa only [Finset.sum_ite_eq] using hasSum_sum (s := F)
      (fun q _ => hasSum_ite_eq q (edge v q i))
  have diff := ((received v i).sub inside).sub (kept_received B A v (W ∪ F) i)
  have raw := (received v i).sub (kept_received B A v W i)
  rw [← diff.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm diff.summable.norm).trans
    ((diff.summable.norm.tsum_le_tsum ?_ raw.summable.abs).trans
      (kept_abs_le_history hb ha size v i))
  intro p
  rw [exterior_term]
  split <;> simp

/-- On the whole group, the error in the signed exterior receipt is
bounded by the sum of the individual history costs. -/
theorem exteriorReceipt_error (hb : Allowance B) (ha : 1 ≤ A) (v : State)
    (S : Lattice → Finset Lattice) (size : ∀ i ∈ F, (S i).card ≤ k) :
    |(∑ i ∈ F, LineWork.work v i) - exteriorReceipt B A F S v| ≤
      ∑ i ∈ F, historyCost B A k v i := by
  have rows := Finset.sum_le_sum fun i hi => exterior_row_error hb ha (size i hi) F v i
  have total := (Finset.abs_sum_le_sum_abs _ _).trans rows
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,internal,sub_zero] at total
  exact total

theorem exterior_export_le_coverDemand (hb : Allowance B) (ha : 1 ≤ A)
    (u : ℝ → State) (q : ℝ) (S : Lattice → Finset Lattice)
    (size : ∀ i ∈ F, (S i).card ≤ k) :
    -exteriorReceipt B A F S (u q) ≤
      coverDemand u (fun i z => historyCost B A k (u z) i) F q := by
  have err := (le_abs_self _).trans (exteriorReceipt_error hb ha (u q) S size)
  rw [coverDemand,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  linarith only [err]

theorem coverReceipt_le_exterior (hb : Allowance B) (ha : 1 ≤ A)
    (u g : ℝ → State) (q : ℝ) (S : Lattice → Finset Lattice)
    (size : ∀ i ∈ F, (S i).card ≤ k) :
    coverReceipt u g (fun i z => historyCost B A k (u z) i) F q ≤
      exteriorReceipt B A F S (u q) :=
  (coverReceipt_le_neg_demand ..).trans (neg_le.mp (exterior_export_le_coverDemand hb ha u q S size))

theorem coverReceipt_le_growth (u g : ℝ → State) {X : Lattice → ℝ → ℝ}
    (q : ℝ) (nn : ∀ i ∈ F, 0 ≤ X i q) :
    coverReceipt u g X F q ≤ ∑ i ∈ F, rowRate u g q i :=
  Finset.sum_le_sum fun i hi =>
    (sub_le_self _ (nn i hi)).trans (sub_le_self _ (abs_nonneg _))

/-- The recorded increase is measured on the same rows and dates. -/
theorem coverReceipt_integral_le_growth (run : Run u g s T) {X : Lattice → ℝ → ℝ}
    (cost : BandError u s T X) (sx : s ≤ x) (xy : x ≤ y) (yt : y < T)
    (F : Finset Lattice) :
    (∫ q in x..y, coverReceipt u g X F q) ≤
      ∑ i ∈ F, (‖(u y).val i‖^2 - ‖(u x).val i‖^2) := by
  rw [coverReceipt_integral run cost sx xy yt F]
  exact Finset.sum_le_sum fun i _ =>
    (sub_le_self _ (intervalIntegral.integral_nonneg xy fun q _ => cost.nn i q)).trans
      (sub_le_self _ (rowError_nn u g xy i))

theorem historyCost_error (run : Run u g s T) (hb : Allowance B) (ha : 1 ≤ A) (k : ℕ) :
    BandError u s T (fun i z => historyCost B A k (u z) i) :=
  ⟨fun i z => historyCost_nn hb ha k (u z) i, fun _ hy i => historyCost_cont run hy hb A k i,
    historyCost_band run hb ha k⟩

/-- The lists may vary with the output and with time. Their membership
need only be measurable on the open interval of integration. -/
theorem exteriorReceipt_integrable (run : Run u g s T) (hb : Allowance B) (ha : 1 ≤ A)
    (sx : s ≤ x) (xy : x ≤ y) (yt : y < T) (S : ℝ → Lattice → Finset Lattice)
    (size : ∀ q ∈ Ioo x y, ∀ i ∈ F, (S q i).card ≤ k)
    (meas : ∀ i ∈ F, ∀ p, MeasurableSet {q : Ioo x y | p ∈ S q i}) :
    IntervalIntegrable (fun q => exteriorReceipt B A F (S q) (u q)) volume x y := by
  have xt := xy.trans_lt yt
  have work : IntervalIntegrable (fun q => ∑ i ∈ F, LineWork.work (u q) i) volume x y := by
    have sub : uIcc x y ⊆ uIcc x T := by
      rw [uIcc_of_le xy,uIcc_of_le xt.le]
      exact Icc_subset_Icc_right yt.le
    simpa only [out,Pi.neg_def,neg_neg] using ((integrable run ⟨sx,xt⟩ F).mono_set sub).neg
  have charge : IntervalIntegrable (fun q => ∑ i ∈ F, historyCost B A k (u q) i) volume x y := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum F
      (fun i _ => (historyCost_error run hb ha k).integrable sx xy yt i)
  have diff : IntervalIntegrable
      (fun q => (∑ i ∈ F, LineWork.work (u q) i) - exteriorReceipt B A F (S q) (u q))
      volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le xy] at work charge ⊢
    have kept : AEMeasurable (fun q => exteriorReceipt B A F (S q) (u q))
        (volume.restrict (Ioo x y)) := by
      apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
      unfold exteriorReceipt
      refine Finset.measurable_fun_sum F fun i hi =>
        keptWork_measurable run sx yt.le B A i (fun q => S q i ∪ F) ?_
      intro p
      simp only [Finset.mem_union,Set.ofPred_or]
      exact (meas i hi p).union (MeasurableSet.const _)
    refine Integrable.mono' charge (work.aestronglyMeasurable.sub kept.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq
    rw [Real.norm_eq_abs]
    exact exteriorReceipt_error hb ha (u q) (S q) (size q hq)
  simpa only [sub_sub_cancel] using work.sub diff

/-- On any subinterval the signed receipt pays the earlier cover.
The choice of extra erasures may be made after choosing the interval. -/
theorem coverReceipt_integral_le_exterior (run : Run u g s T) (hb : Allowance B) (ha : 1 ≤ A)
    (sx : s ≤ x) (xy : x ≤ y) (yt : y < T) (S : ℝ → Lattice → Finset Lattice)
    (size : ∀ q ∈ Ioo x y, ∀ i ∈ F, (S q i).card ≤ k)
    (meas : ∀ i ∈ F, ∀ p, MeasurableSet {q : Ioo x y | p ∈ S q i}) :
    (∫ q in x..y, coverReceipt u g (fun i z => historyCost B A k (u z) i) F q) ≤
      ∫ q in x..y, exteriorReceipt B A F (S q) (u q) :=
  intervalIntegral.integral_mono_on_of_le_Ioo xy
    ((coverReceipt_cont run (historyCost_error run hb ha k) sx xy yt F).intervalIntegrable_of_Icc xy)
    (exteriorReceipt_integrable run hb ha sx xy yt S size meas)
    (fun q hq => coverReceipt_le_exterior hb ha u g q (S q) (size q hq))

/-- Outward work on the retained crossing edges is bounded by the
later demand even when the lists change during the interval. -/
theorem exterior_export_integral_le_coverDemand (run : Run u g s T)
    (hb : Allowance B) (ha : 1 ≤ A) (sx : s ≤ x) (xy : x ≤ y) (yt : y < T)
    (S : ℝ → Lattice → Finset Lattice)
    (size : ∀ q ∈ Ioo x y, ∀ i ∈ F, (S q i).card ≤ k)
    (meas : ∀ i ∈ F, ∀ p, MeasurableSet {q : Ioo x y | p ∈ S q i}) :
    (∫ q in x..y, -exteriorReceipt B A F (S q) (u q)) ≤
      ∫ q in x..y, coverDemand u (fun i z => historyCost B A k (u z) i) F q :=
  intervalIntegral.integral_mono_on_of_le_Ioo xy
    (exteriorReceipt_integrable run hb ha sx xy yt S size meas).neg
    ((coverDemand_cont run (historyCost_error run hb ha k) sx xy yt F).intervalIntegrable_of_Icc xy)
    (fun q hq => exterior_export_le_coverDemand hb ha u q (S q) (size q hq))

/-- One family of earlier dates works for every subdivision and all
admissible lists. The amount covers the later net export. The earlier
net receipt and energy gain each cover that amount. The two intervals
may use different lists. -/
theorem PriorCover.exterior {c z reserve : ℝ}
    (paid : PriorCover (coverReceipt u g (fun i q => historyCost B A k (u q) i) F)
      (coverDemand u (fun i q => historyCost B A k (u q) i) F) x c z reserve)
    (run : Run u g s T) (hb : Allowance B) (ha : 1 ≤ A) (sx : s ≤ x) (zt : z < T) :
    ∃ f : Icc c z → ℝ, StrictMono f ∧ (∀ a, f a ∈ Ioo x c) ∧
      ∀ a b, a < b →
        let X := fun i q => historyCost B A k (u q) i
        let amount := ∫ q in a.val..b.val, coverDemand u X F q
        0 < amount ∧ (∫ q in f a..f b, coverReceipt u g X F q) = amount ∧
        amount ≤ (∑ i ∈ F, (‖(u (f b)).val i‖^2 - ‖(u (f a)).val i‖^2)) ∧
        (∀ S : ℝ → Lattice → Finset Lattice,
          (∀ q ∈ Ioo (f a) (f b), ∀ i ∈ F, (S q i).card ≤ k) →
          (∀ i ∈ F, ∀ p, MeasurableSet {q : Ioo (f a) (f b) | p ∈ S q i}) →
          amount ≤ ∫ q in f a..f b, exteriorReceipt B A F (S q) (u q)) ∧
        (∀ S : ℝ → Lattice → Finset Lattice,
          (∀ q ∈ Ioo a.val b.val, ∀ i ∈ F, (S q i).card ≤ k) →
          (∀ i ∈ F, ∀ p, MeasurableSet {q : Ioo a.val b.val | p ∈ S q i}) →
          (∫ q in a.val..b.val, -exteriorReceipt B A F (S q) (u q)) ≤ amount) := by
  obtain ⟨f,mono,early,same,before,_⟩ := paid
  refine ⟨f,mono,early,?_⟩
  intro a b ab
  have left := sx.trans (early a).1.le
  have right := (early b).2.trans_le b.property.1
  have stop := b.property.2.trans_lt zt
  have endEarly := right.trans stop
  have startLate := left.trans ((early a).2.le.trans a.property.1)
  have eq := same a b ab.le
  have pos := before a (f b) ⟨mono ab,(early b).2.le⟩
  exact ⟨pos.trans_eq eq,eq,eq.ge.trans (coverReceipt_integral_le_growth run
    (historyCost_error run hb ha k) left (mono ab).le endEarly F),
    fun S size meas => eq.ge.trans
      (coverReceipt_integral_le_exterior run hb ha left (mono ab).le endEarly S size meas),
    exterior_export_integral_le_coverDemand run hb ha startLate ab.le stop⟩

end
end APulso.CutFlow
