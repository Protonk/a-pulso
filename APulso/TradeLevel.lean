import APulso.TradeFixed

/-! Compare suppliers at one delivery date. Their earlier signed
receipts add at a common date because transfers within the list
cancel. Their target levels add by the same calculation. -/

namespace APulso.CutFlow.Trade
open Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Filter
noncomputable section

/-- Signed import into D from outside D and P, from the cutoff through y. -/
def receiptTo (u : ℝ → State) (b₀ y : ℝ) (D P : Finset Lattice) :=
  ∫ q in b₀..y, boundaryIn (u q) D P

/-- Set aside equal amounts at both ends of the earlier receipts. -/
def level (u : ℝ → State) (b₀ a b m t : ℝ) (D P : Finset Lattice) :=
  (receiptTo u b₀ a D P - m * (∫ q in a..b, traffic (u q) D P)) / 2 +
    m * ∫ q in a..t, traffic (u q) D P

variable {u g : ℝ → State} {s T b₀ y a b t : ℝ} {D P : Finset Lattice}

theorem receiptTo_sum (run : Run u g s T) (sb : s ≤ b₀) (by' : b₀ ≤ y) (yt : y < T)
    (off : Disjoint D P) :
    receiptTo u b₀ y D P = ∑ p ∈ D, receiptTo u b₀ y {p} P := by
  have single (p) (hp : p ∈ D) := off.mono_left (Finset.singleton_subset_iff.mpr hp)
  have eq (v : State) : boundaryIn v D P = ∑ p ∈ D, boundaryIn v {p} P := by
    rw [boundaryIn_eq v off]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun p hp => (boundaryIn_eq v (single p hp)).symm)
    simp only [flow,out,Finset.sum_singleton,sub_neg_eq_add,Finset.sum_add_distrib]
  unfold receiptTo
  rw [← intervalIntegral.integral_finsetSum
    (fun p hp => boundaryIn_integrable run sb by' yt (single p hp))]
  simp only [eq]

private theorem traffic_sum (run : Run u g s T) (sa : s ≤ a) (at' : a ≤ t) (tt : t < T)
    (D P : Finset Lattice) :
    (∫ q in a..t, traffic (u q) D P) = ∑ p ∈ D, ∫ q in a..t, traffic (u q) {p} P := by
  rw [← intervalIntegral.integral_finsetSum
    (fun p _ => (traffic_cont run sa at' tt {p} P).intervalIntegrable_of_Icc at')]
  simp only [traffic,Finset.sum_singleton]

theorem level_sum (run : Run u g s T) (sb : s ≤ b₀) (ba : b₀ ≤ a) (ht : t ∈ Icc a b)
    (bt : b < T) (off : Disjoint D P) (m : ℝ) :
    level u b₀ a b m t D P = ∑ p ∈ D, level u b₀ a b m t {p} P := by
  have ab := ht.1.trans ht.2
  unfold level
  rw [receiptTo_sum run sb ba (ab.trans_lt bt) off,
    traffic_sum run (sb.trans ba) ab bt D P,
    traffic_sum run (sb.trans ba) ht.1 (ht.2.trans_lt bt) D P,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div,
    ← Finset.sum_add_distrib]

variable {d e m : ℝ} {C : Lattice → ℝ} {L F U : Finset Lattice}
  (h : FixedSupply u b₀ d e m C L F U) (run : Run u g s T)
  (sb : s ≤ b₀) (bd : b₀ ≤ d) (et : e ≤ T) (mp : 0 < m) (sub : D ⊆ L) (ne : D.Nonempty)

include h run sb bd et mp sub ne

theorem FixedSupply.level_pos_lt (ht : t ∈ Icc a b) (inside : Icc a b ⊆ Ioo d e) :
    0 < level u b₀ a b m t D (F ∪ U) ∧
    level u b₀ a b m t D (F ∪ U) < receiptTo u b₀ a D (F ∪ U) := by
  have ab := ht.1.trans ht.2
  have ha := inside (left_mem_Icc.mpr ab)
  have hb := inside (right_mem_Icc.mpr ab)
  have ba := bd.trans ha.1.le
  have cont := traffic_cont run sb (ba.trans ab) (hb.2.trans_le et) D (F ∪ U)
  have nn (q) : 0 ≤ traffic (u q) D (F ∪ U) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have enough : m * (∫ q in a..b, traffic (u q) D (F ∪ U)) < receiptTo u b₀ a D (F ∪ U) := by
    refine lt_of_le_of_lt ?_ (h.paid a ha b hb D sub ne)
    exact (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ba ab le_rfl
      (Eventually.of_forall nn) (cont.intervalIntegrable_of_Icc (ba.trans ab))) mp.le).trans
        (le_add_of_nonneg_left (by positivity))
  have low := mul_nonneg mp.le (intervalIntegral.integral_nonneg (μ := volume)
    ht.1 (fun q _ => nn q))
  have high := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall nn)
    ((cont.mono (Icc_subset_Icc_left ba)).intervalIntegrable_of_Icc (μ := volume) ab)) mp.le
  unfold level
  constructor <;> linarith only [enough,low,high]

theorem FixedSupply.level_strictMonoOn (ab : a < b) (inside : Icc a b ⊆ Ioo d e) :
    StrictMonoOn (fun t => level u b₀ a b m t D (F ∪ U)) (Icc a b) := by
  have sa := sb.trans (bd.trans (inside (left_mem_Icc.mpr ab.le)).1.le)
  have bt := (inside (right_mem_Icc.mpr ab.le)).2.trans_le et
  have cont := traffic_cont run sa ab.le bt D (F ∪ U)
  have pos (q) (hq : q ∈ Icc a b) : 0 < traffic (u q) D (F ∪ U) := by
    refine lt_of_lt_of_le ?_ (traffic_mono (u q) (G := F) Finset.subset_union_left)
    refine Finset.sum_pos (fun p hp => ?_) ne
    have off := (Finset.disjoint_union_right.mp h.off).1
    simpa only [exteriorWork,if_neg (Finset.disjoint_left.mp off (sub hp)),one_mul] using
      ((h.live q (inside hq)).1 p (sub hp)).2
  intro x hx y hy xy
  have part := Icc_subset_Icc hx.1 hy.2
  have rise := intervalIntegral.integral_pos xy (cont.mono part)
    (fun q hq => (pos q (part (Ioc_subset_Icc_self hq))).le)
    ⟨x,left_mem_Icc.mpr xy.le,pos x hx⟩
  have start := (cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  have finish := (cont.mono part).intervalIntegrable_of_Icc (μ := volume) xy.le
  have step := (lt_add_of_pos_right _ rise).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals start finish)
  exact add_lt_add_right (mul_lt_mul_of_pos_left step mp) _

end
end APulso.CutFlow.Trade
