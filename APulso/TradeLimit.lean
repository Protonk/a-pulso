import APulso.TradeFixed

/-! Restore all earlier exchanges with the company and the retired
keys. For m ≥ 1 the suppliers' own signed gains before the delivery
interval still cover its gross trade at the full rate. -/

namespace APulso.CutFlow.Trade
open Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

variable {u g : ℝ → State} {s T b₀ d e m a b : ℝ} {C : Lattice → ℝ}
    {D L F U : Finset Lattice}

theorem FixedSupply.prior_net (h : FixedSupply u b₀ d e m C L F U)
    (run : Run u g s T) (sb : s ≤ b₀) (ba : b₀ < a) (ab : a < b) (bt : b < T)
    (inside : Icc a b ⊆ Ioo d e) (sub : D ⊆ L) (ne : D.Nonempty) :
    99/100 * (∑ p ∈ D, ‖(u b).val p‖^2) +
      (m-1) * (∫ q in b₀..a, traffic (u q) D (F ∪ U)) +
      m * (∫ q in a..b, traffic (u q) D (F ∪ U)) < -(∫ q in b₀..a, out (u q) D) := by
  have old := (traffic_cont run sb ba.le (ab.trans bt) D (F ∪ U)).intervalIntegrable_of_Icc
    (μ := volume) ba.le
  have now := (traffic_cont run (sb.trans ba.le) ab.le bt D (F ∪ U)).intervalIntegrable_of_Icc
    (μ := volume) ab.le
  have payment := h.paid a (inside (left_mem_Icc.mpr ab.le)) b (inside (right_mem_Icc.mpr ab.le))
    D sub ne
  rw [bill,← intervalIntegral.integral_add_adjacent_intervals old now,
    boundaryIn_integral run sb ba.le (ab.trans bt) (h.off.mono_left sub)] at payment
  have bound := intervalIntegral.integral_mono_on ba.le
    ((flow_cont run sb ba.le (ab.trans bt) D (F ∪ U)).intervalIntegrable_of_Icc ba.le)
    old (fun q _ => traffic_mono (u q) (Finset.Subset.refl _))
  linarith only [payment,bound]

private theorem net_le_score (run : Run u g s T) (sb : s ≤ b₀) (ba : b₀ < a) (at' : a < T)
    (D : Finset Lattice) : -(∫ q in b₀..a, out (u q) D) ≤ score u b₀ a := by
  have past := attained_prefix run ⟨sb.trans_lt ba,at'⟩
  have each (p) (_ : p ∈ D) := integrable past ⟨sb,ba⟩ {p}
  have expand : (∫ q in b₀..a, out (u q) D) = ∑ p ∈ D, ∫ q in b₀..a, out (u q) {p} := by
    simpa only [out,Finset.sum_singleton,Finset.sum_neg_distrib] using
      intervalIntegral.integral_finsetSum each
  rw [expand,← Finset.sum_neg_distrib]
  exact (Finset.sum_le_sum fun p _ => le_max_left _ 0).trans
    ((gains past ⟨sb,ba⟩).sum_le_tsum D (fun _ _ => gain_nn ..))

/-- The right side is the total of net gains on the whole lattice
through the opening date. It is bounded uniformly by attained_score_bound. -/
theorem FixedSupply.limit (h : FixedSupply u b₀ d e m C L F U)
    (run : Run u g s T) (sb : s ≤ b₀) (mp : 1 ≤ m)
    (I : Trade u s T F 1) (start : b₀ < I.a) (inside : Icc I.a I.b ⊆ Ioo d e) :
    99/100 * ((∑ p ∈ L, ‖(u I.b).val p‖^2) + m * I.total) < score u b₀ I.a := by
  have ne : L.Nonempty := by
    by_contra! empty
    have many := h.many
    simp [empty] at many
  have net := (h.prior_net run sb start I.span I.stop inside (Finset.Subset.refl _) ne).trans_le
    (net_le_score run sb start (I.span.trans I.stop) L)
  have past := intervalIntegral.integral_nonneg (μ := volume) start.le
    (f := fun q => traffic (u q) L (F ∪ U)) (fun q _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have supply := (I.supply_on run (fun q hq => h.live q (inside hq))).1
  rw [I.sum_net_flow run (Finset.disjoint_union_right.mp h.off).1,one_mul,read] at supply
  have gross := intervalIntegral.integral_mono_on I.span.le
    ((flow_cont run I.start I.span.le I.stop L F).intervalIntegrable_of_Icc (μ := volume) I.span.le)
    ((traffic_cont run I.start I.span.le I.stop L (F ∪ U)).intervalIntegrable_of_Icc I.span.le)
    (fun q _ => traffic_mono (u q) Finset.subset_union_left)
  have high := ((lt_div_iff₀ (show 0 < I.total from I.pos)).mp supply).trans_le gross
  linarith only [net,mul_nonneg (sub_nonneg.mpr mp) past,
    mul_lt_mul_of_pos_left high (zero_lt_one.trans_le mp)]

end
end APulso.CutFlow.Trade
