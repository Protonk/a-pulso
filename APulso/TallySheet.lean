import APulso.TallyCrowd
import APulso.TallyStripMeasure

/-! Take the supremum over splits separately for each ordered pair.
The test date r stays fixed as the closing date advances, so disjoint
lists can keep all their earlier credits. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Set Filter MeasureTheory
noncomputable section

def sheetSplit (u g : ℝ → State) (r b : ℝ) (p k : Lattice) (x : ℝ) :=
  min (∫ q in r..x, receiving u g r q p * receiving u g r q k)
    (∫ q in x..b, matched u g r q p * matched u g r q k)

/-- Each pair chooses its own split before adding down the sheet. -/
def sheetPair (u g : ℝ → State) (r b : ℝ) (p k : Lattice) :=
  if k = p ∨ k = -p then 0 else sSup (sheetSplit u g r b p k '' Ioo r b)

def tallySheet (u g : ℝ → State) (r b : ℝ) (F : Finset Lattice) :=
  ∑ p ∈ F, ∑ k ∈ F, sheetPair u g r b p k

variable {u g : ℝ → State} {s T r a t b d x : ℝ}

/-- A pair of either kind of rates is integrable on every closed prefix. -/
private theorem product_on_prefix (R : Lattice → ℝ → ℝ) (hb : b ∈ Ioo r T)
    (nn : ∀ p q, 0 ≤ R p q)
    (hi : ∀ p, IntervalIntegrable (fun q => (R p q)^2) volume r T) (p k : Lattice) :
    IntervalIntegrable (fun q => R p q * R k q) volume r b := by
  have rt := (hb.1.trans hb.2).le
  let U (i : Lattice) := Real.sqrt (∫ q in r..T, (R i q)^2)
  have rates : RectRates {p,k} R U r T := by
    refine ⟨rt,fun i _ q _ => nn i q,fun i _ => hi i,fun i _ => ?_⟩
    exact (Real.sq_sqrt (intervalIntegral.integral_nonneg rt (fun _ _ => sq_nonneg _))).ge
  apply (rates.integrable_product (p := p) (k := k) (by simp) (by simp)).mono_set
  rw [uIcc_of_le hb.1.le,uIcc_of_le rt]
  exact Icc_subset_Icc_right hb.2.le

private theorem matched_product (run : Run u g s T) (hr : r ∈ Ico s T)
    (hb : b ∈ Ioo r T) (p k : Lattice) :
    IntervalIntegrable (fun q => matched u g r q p * matched u g r q k) volume r b := by
  refine product_on_prefix (fun i q => matched u g r q i) hb
    (fun _ _ => matched_nn ..) (fun i => ?_) p k
  simpa only [Finset.sum_singleton] using matched_sum_sq_integrable_end run hr {i}

private theorem split_upper (run : Run u g s T) (hr : r ∈ Ico s T)
    (hb : b ∈ Ioo r T) (p k : Lattice) :
    (∫ q in r..b, matched u g r q p * matched u g r q k) ∈
      upperBounds (sheetSplit u g r b p k '' Ioo r b) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (min_le_right _ _).trans (intervalIntegral.integral_mono_interval hx.1.le hx.2.le
    le_rfl (Eventually.of_forall fun _ => mul_nonneg (matched_nn ..) (matched_nn ..))
    (matched_product run hr hb p k))

private theorem split_le_pair (run : Run u g s T) (hr : r ∈ Ico s T)
    (hb : b ∈ Ioo r T) (p k : Lattice) (different : ¬ (k = p ∨ k = -p))
    (hx : x ∈ Ioo r b) : sheetSplit u g r b p k x ≤ sheetPair u g r b p k := by
  rw [sheetPair,if_neg different]
  exact le_csSup ⟨_,split_upper run hr hb p k⟩ ⟨x,hx,rfl⟩

theorem sheetPair_nn (run : Run u g s T) (hr : r ∈ Ico s T)
    (hb : b ∈ Ioo r T) (p k : Lattice) : 0 ≤ sheetPair u g r b p k := by
  by_cases h : k = p ∨ k = -p
  · simp [sheetPair,h]
  obtain ⟨x,rx,xb⟩ := exists_between hb.1
  apply le_trans _ (split_le_pair run hr hb p k h (show x ∈ Ioo r b from ⟨rx,xb⟩))
  exact le_min (intervalIntegral.integral_nonneg rx.le fun _ _ =>
    mul_nonneg (receiving_nn ..) (receiving_nn ..))
    (intervalIntegral.integral_nonneg xb.le fun _ _ => mul_nonneg (matched_nn ..) (matched_nn ..))

/-- One common upper bound works for every split, even on a miss. -/
theorem sheetPair_le (run : Run u g s T) (hr : r ∈ Ico s T)
    (hb : b ∈ Ioo r T) (p k : Lattice) :
    sheetPair u g r b p k ≤ ∫ q in r..b, matched u g r q p * matched u g r q k := by
  unfold sheetPair
  split
  · exact intervalIntegral.integral_nonneg hb.1.le fun _ _ =>
      mul_nonneg (matched_nn ..) (matched_nn ..)
  exact csSup_le ((nonempty_Ioo.mpr hb.1).image _) (split_upper run hr hb p k)

theorem sheetPair_mono (run : Run u g s T) (hr : r ∈ Ico s T)
    (rb : r < b) (bd : b ≤ d) (dt : d < T) (p k : Lattice) :
    sheetPair u g r b p k ≤ sheetPair u g r d p k := by
  by_cases h : k = p ∨ k = -p
  · simp [sheetPair,h]
  have hd : d ∈ Ioo r T := ⟨rb.trans_le bd,dt⟩
  rw [sheetPair,if_neg h]
  refine csSup_le ((nonempty_Ioo.mpr rb).image _) ?_
  rintro _ ⟨x,hx,rfl⟩
  refine le_trans ?_ (split_le_pair run hr hd p k h (show x ∈ Ioo r d from
    ⟨hx.1,hx.2.trans_le bd⟩))
  have part := (matched_product run hr hd p k).mono_set
    (show uIcc x d ⊆ uIcc r d by
      rw [uIcc_of_le (hx.2.le.trans bd),uIcc_of_le hd.1.le]
      exact Icc_subset_Icc_left hx.1.le)
  exact min_le_min le_rfl (intervalIntegral.integral_mono_interval le_rfl hx.2.le bd
    (Eventually.of_forall fun _ => mul_nonneg (matched_nn ..) (matched_nn ..)) part)

/-- The giving column on the entire interval pays for every pair's choice. -/
theorem tallySheet_le (run : Run u g s T) (hr : r ∈ Ico s T)
    (hb : b ∈ Ioo r T) (F : Finset Lattice) :
    tallySheet u g r b F ≤ ∫ q in r..b, (∑ p ∈ F, matched u g r q p)^2 := by
  let f (p k : Lattice) (q : ℝ) := matched u g r q p * matched u g r q k
  have each (p k : Lattice) (_ : k ∈ F) : IntervalIntegrable (f p k) volume r b :=
    matched_product run hr hb p k
  have row (p : Lattice) (_ : p ∈ F) :
      IntervalIntegrable (fun q => ∑ k ∈ F, f p k q) volume r b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F (each p)
  simp_rw [sq,Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum row]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [intervalIntegral.integral_finsetSum (each p)]
  exact Finset.sum_le_sum fun k _ => sheetPair_le run hr hb p k

theorem sheet_bounded_of_join (run : Run u g s T) (hr : r ∈ Ico s T)
    (join : Joins u g s T) :
    ∃ B : ℝ, ∀ b ∈ Ioo r T, ∀ F : Finset Lattice, tallySheet u g r b F ≤ B := by
  obtain ⟨B,cap⟩ := (matched_tally_criterion run hr).mp join
  exact ⟨B,fun b hb F => (tallySheet_le run hr hb F).trans (cap b hb F)⟩

/-- Keep the block's split. Expanding the earlier column back to r
can only increase the credit, since the rate already uses the test at r. -/
theorem twoCredit_le_sheet (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t < b) (bt : b < T) (F : Finset Lattice) :
    twoCredit F (fun p q => receiving u g r q p) (fun p q => matched u g r q p) a t b ≤
      tallySheet u g r b F := by
  have rt := ra.trans_lt at'
  have hb : b ∈ Ioo r T := ⟨rt.trans tb,bt⟩
  unfold twoCredit tallySheet
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
  split
  · exact sheetPair_nn run hr hb p k
  next different =>
    refine le_trans ?_ (split_le_pair run hr hb p k different (show t ∈ Ioo r b from ⟨rt,tb⟩))
    have hi := product_on_prefix (fun i q => receiving u g r q i)
      (show t ∈ Ioo r T from ⟨rt,tb.trans bt⟩) (fun _ _ => receiving_nn ..)
      (receiving_sq_integrable run hr) p k
    exact min_le_min (intervalIntegral.integral_mono_interval ra at'.le le_rfl
      (Eventually.of_forall fun _ => mul_nonneg (receiving_nn ..) (receiving_nn ..)) hi) le_rfl

/-- Retain the old pairs at the new closing date. Cross terms can be ignored. -/
theorem tallySheet_union (run : Run u g s T) (hr : r ∈ Ico s T)
    (rb : r < b) (bd : b ≤ d) (dt : d < T) {F G : Finset Lattice} (dis : Disjoint F G) :
    tallySheet u g r b F + tallySheet u g r d G ≤ tallySheet u g r d (F ∪ G) := by
  have nn := sheetPair_nn run hr (show d ∈ Ioo r T from ⟨rb.trans_le bd,dt⟩)
  unfold tallySheet
  rw [Finset.sum_union dis]
  refine add_le_add (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum fun p _ => ?_)
  · exact (Finset.sum_le_sum fun k _ => sheetPair_mono run hr rb bd dt p k).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun k _ _ => nn p k))
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun k _ _ => nn p k)

/-- Accumulate a fixed amount on each fresh list. The final date and
the finite union of lists may depend on the requested budget. -/
theorem sheet_of_blocks (run : Run u g s T) (hr : r ∈ Ico s T)
    (blocks : ∃ ε : ℝ, 0 < ε ∧ ∀ a₀ ∈ Ico r T, ∀ H : Finset Lattice,
      ∃ a t b : ℝ, a₀ ≤ a ∧ a < t ∧ t < b ∧ b < T ∧
        ∃ F : Finset Lattice, Disjoint F H ∧ ε ≤ twoCredit F
          (fun p x => receiving u g r x p) (fun p y => matched u g r y p) a t b)
    (B : ℝ) :
    ∃ b ∈ Ioo r T, ∃ F : Finset Lattice, B < tallySheet u g r b F := by
  obtain ⟨ε,pos,next⟩ := blocks
  obtain ⟨n,hn⟩ := exists_nat_gt (B/ε)
  suffices ∃ b ∈ Ioo r T, ∃ F : Finset Lattice, (n:ℝ)*ε ≤ tallySheet u g r b F by
    obtain ⟨b,hb,F,paid⟩ := this
    exact ⟨b,hb,F,((div_lt_iff₀ pos).mp hn).trans_le paid⟩
  clear hn
  induction n with
  | zero =>
    obtain ⟨b,rb,bt⟩ := exists_between hr.2
    exact ⟨b,⟨rb,bt⟩,∅,by simp [tallySheet]⟩
  | succ n ih =>
    obtain ⟨b,hb,F,prior⟩ := ih
    obtain ⟨a,t,d,ba,at',td,dt,G,dis,more⟩ := next b ⟨hb.1.le,hb.2⟩ F
    have bd := ba.trans_lt (at'.trans td)
    have paid := more.trans (twoCredit_le_sheet run hr (hb.1.le.trans ba) at' td dt G)
    refine ⟨d,⟨hb.1.trans bd,dt⟩,F ∪ G,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add prior paid).trans (tallySheet_union run hr hb.1 bd.le dt dis.symm)

end
end APulso.CutFlow
