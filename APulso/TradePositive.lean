import APulso.TradeSum
import APulso.HistoryInventory

/-! A single inventory dominates the ordered transfers throughout an
attained interval, including when the two directions nearly cancel. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Finset
noncomputable section

variable {u g : ℝ → State} {s T a b : ℝ}

private theorem edge_cap {v : State} {V : Lattice → ℝ} (cap : ∀ p, ‖v.val p‖ ≤ V p)
    (p i : Lattice) : |edge v p i| ≤ 2 * V i * length i * (V p * V (i-p)) := by
  have nn (q) := (norm_nonneg _).trans (cap q)
  rw [edge,abs_mul,abs_of_pos zero_lt_two,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans ?_) zero_le_two
  refine mul_le_mul (cap i) ((ReturnQuota.at_output v i p).trans ?_) (norm_nonneg _) (nn i)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (cap p) (cap _) (norm_nonneg _) (nn p)) (norm_nonneg _)

/-- Take the positive part after summing across the company at each
outside key. The sum over those keys is continuous in either direction. -/
theorem positive_cont_dir (run : Run u g s T) (sa : s ≤ a) (ab : a ≤ b) (bt : b < T)
    (F : Finset Lattice) (d : ℝ) :
    ContinuousOn (fun q => ∑' p, max (exteriorWork (u q) F d p) 0) (Icc a b) := by
  obtain ⟨V,hv⟩ := inventory run (show b ∈ Ico s T from ⟨sa.trans ab,bt⟩)
  have cap (q) (hq : q ∈ Icc a b) (p) : ‖(u q).val p‖ ≤ V p := by
    have force := intervalIntegral.integral_nonneg (μ := volume) run.lt.le
      (f := fun t => ‖(g t).val p‖^2 / length p^2) (fun _ _ => by positivity)
    exact le_of_sq_le_sq ((le_add_of_nonneg_right force).trans
      (hv.covers p q ⟨sa.trans hq.1,hq.2⟩)) (hv.nn p)
  have conv := SupplyConvolution.converges hv.zero hv.zero hv.slope hv.slope
  have major : Summable (fun p => ∑ i ∈ F, 2 * V i * length i * (V p * V (i-p))) :=
    summable_sum fun i _ => (conv i).mul_left _
  refine continuousOn_tsum (fun p => (exteriorWork_cont run sa ab bt F d p).sup continuousOn_const)
    (major.mul_left |d|) ?_
  intro p q hq
  rw [Real.norm_of_nonneg (le_max_right ..)]
  refine (max_le (le_abs_self _) (abs_nonneg _)).trans ?_
  have bound : (∑ i ∈ F, |edge (u q) p i|) ≤ ∑ i ∈ F, 2 * V i * length i * (V p * V (i-p)) :=
    sum_le_sum fun i _ => edge_cap (cap q hq) p i
  unfold exteriorWork
  split
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) ((sum_nonneg fun _ _ => abs_nonneg _).trans bound)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans bound) (abs_nonneg _)

theorem positive_cont (run : Run u g s T) (sa : s ≤ a) (ab : a ≤ b) (bt : b < T)
    (F : Finset Lattice) :
    ContinuousOn (fun q => ∑' p, max (exteriorWork (u q) F 1 p) 0) (Icc a b) :=
  positive_cont_dir run sa ab bt F 1

end
end APulso.CutFlow.Trade
