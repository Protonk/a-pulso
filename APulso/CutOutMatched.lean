import APulso.CutThreshold

/-! With the first date fixed, only bounded instantaneous outward
work can fail the matching tests. Compare on attained intervals
before taking the right limit on a finite list. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r t : ℝ}

/-- The positive part is taken after integrating. A positive time
step lets us move the division through that positive part. -/
theorem loss_right (h : Run u g s T) (ht : t ∈ Ico s T) (p : Lattice) :
    Tendsto (fun b => loss u t b p / (b-t)) (𝓝[>] t) (𝓝 (max (out (u t) {p}) 0)) := by
  have d := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).mp
    (terminal_out_rate h ht p).Ioi_of_Ici
  have lim := d.neg
  rw [neg_neg] at lim
  refine (lim.max (tendsto_const_nhds (x := (0:ℝ)))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with b hb
  simp only [loss,slope_def_field]
  rw [← neg_div,neg_sub,← eq_sub_of_add_eq (work_split h ht ⟨hb.1.le,hb.2⟩ p)]
  simpa only [zero_div] using max_div_div_right (sub_nonneg.mpr hb.1.le)
    (∫ q in t..b, out (u q) {p}) 0

/-- The same constant works for every attained middle date and
every finite selection, including a list chosen at that date. -/
theorem out_matched_bound (h : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo r T, ∀ F : Finset Lattice,
      (∑ p ∈ F, max (out (u t) {p}) 0) ≤ (∑ p ∈ F, matched u g r t p) + K := by
  obtain ⟨K,kn,cap⟩ := peak_sandwich h hr
  refine ⟨K,kn,fun t ht F => ?_⟩
  have st : t ∈ Ico s T := ⟨hr.1.trans ht.1.le,ht.2⟩
  rw [add_comm, ← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  refine le_of_tendsto (tendsto_finsetSum F fun p _ =>
    (loss_right h st p).sub (peakRow_right h st r p)) ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with b hb
  simp only [← sub_div, ← Finset.sum_div]
  rw [div_le_iff₀ (sub_pos.mpr hb.1)]
  -- Each discarded row contributes a nonnegative difference.
  have total := (attained_losses h st.1 hb.1 hb.2).sub (peak_sum h st.1 hb.1 hb.2 r)
  exact ((total.summable.sum_le_tsum F (fun p _ => sub_nonneg.mpr (peakRow_le ..))).trans_eq
    total.tsum_eq).trans (sub_le_iff_le_add'.mpr (cap t b ht.1 hb.1 hb.2).2)

end
end APulso.CutFlow
