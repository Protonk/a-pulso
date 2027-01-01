import APulso.TradeBoundary
import APulso.HistoryOrders

/-! Spend the heat at the supplier. Only the size of the other
list enters this bound. Take absolute values before summing either
endpoint, so it covers trade in both directions. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Finset Filter
noncomputable section

variable {u g : ℝ → State} {s T b₀ z l c : ℝ} {k : ℕ}
    {p : Lattice} {L F : Finset Lattice} {C : Lattice → ℝ}

/-- The input estimate saved when choosing the first allowance. -/
def InputReserve (u : ℝ → State) (b₀ T : ℝ) (C : Lattice → ℝ) (l : ℝ) (k : ℕ) : Prop :=
  ∀ i ≠ 0, 2*k/(l^2*length i^2) * (∫ w in b₀..T, Brocot.inputSquares (u w) i) ≤ C i^2

def traffic (v : State) (L F : Finset Lattice) :=
  ∑ p ∈ L, ∑ i ∈ F, |edge v p i|

theorem traffic_cont {a : ℝ} (run : Run u g s T) (sa : s ≤ a) (az : a ≤ z)
    (zt : z < T) (L F : Finset Lattice) :
    ContinuousOn (fun q => traffic (u q) L F) (Icc a z) := by
  refine continuousOn_finsetSum L fun p _ => continuousOn_finsetSum F fun i _ => ?_
  simpa only [flow,sum_singleton] using (flow_cont run sa az zt {p} {i}).abs

theorem traffic_mono (v : State) {G : Finset Lattice} (sub : G ⊆ F) :
    flow v L G ≤ traffic v L F := by
  refine sum_le_sum fun p _ => ?_
  exact (sum_le_sum fun i _ => le_abs_self (edge v p i)).trans
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => abs_nonneg _)

theorem neg_flow_le (v : State) : -flow v L F ≤ traffic v L F := by
  rw [flow,← sum_neg_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_neg_distrib]
  exact sum_le_sum fun _ _ => neg_le_abs _

private theorem heat_price (v : State) (ne : p ≠ 0) (cp : 0 ≤ c)
    (lp : 0 < l) (size : l^2*c^2*(F.card:ℝ) ≤ k) :
    c * (∑ i ∈ F, |edge v p i|) ≤ profile 1 v.val p^2 +
      2*k/(l^2*length p^2) * Brocot.inputSquares v p := by
  have pos := zero_lt_one.trans_le (frequency_gap ne)
  have nn := Brocot.inputSquares_nn v p
  have rev : (∑ i ∈ F, |edge v p i|) = ∑ i ∈ F, |edge v i p| :=
    sum_congr rfl fun i _ => by rw [reverse,abs_neg]
  rw [rev,profile,pow_one]
  refine (mul_le_mul_of_nonneg_left (edge_list_cost (le_refl F.card) v p) cp).trans ?_
  let d := Real.sqrt (F.card * Brocot.inputSquares v p)
  have young : c * (2 * ‖v.val p‖ * d) ≤
      (length p * ‖v.val p‖)^2 + (c*d/length p)^2 := by
    have h := sq_nonneg (length p * ‖v.val p‖ - c*d/length p)
    rw [sub_sq] at h
    rw [show c * (2 * ‖v.val p‖ * d) =
      2 * (length p * ‖v.val p‖) * (c*d/length p) by field_simp]
    linarith only [h]
  refine young.trans (add_le_add le_rfl ?_)
  unfold d
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  have large := mul_le_mul_of_nonneg_right size nn
  nlinarith only [large,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) nn]

/-- No simultaneity or sign assumption on the transactions in F. -/
theorem heat_row (run : Run u g s T) (hb : b₀ ∈ Ico s T) (hz : z ∈ Ico b₀ T)
    (reserve : InputReserve u b₀ T C l k) (lp : 0 < l) (cp : 0 ≤ c)
    (size : l^2*c^2*(F.card:ℝ) ≤ k) (ne : p ≠ 0) :
    c * (∫ q in b₀..z, ∑ i ∈ F, |edge (u q) p i|) ≤
      (∫ q in b₀..z, profile 1 (u q).val p^2) + C p^2 := by
  have heat : IntervalIntegrable (fun q => profile 1 (u q).val p^2) volume b₀ z := by
    simp only [profile,pow_one]
    exact (((OutputMass.row_cont (run.arc z ⟨hb.1.trans hz.1,hz.2⟩).regular p).norm.const_mul
      (length p)).pow 2 |>.mono (Icc_subset_Icc_left hb.1)).intervalIntegrable_of_Icc hz.1
  have step := inputSquares_integrable run hb p
  have localCost := step.mono_set (show uIcc b₀ z ⊆ uIcc b₀ T by
    rw [uIcc_of_le hz.1,uIcc_of_le hb.2.le]
    exact Icc_subset_Icc_right hz.2.le)
  have trades : ContinuousOn (fun q => ∑ i ∈ F, |edge (u q) p i|) (Icc b₀ z) := by
    simpa only [traffic,sum_singleton] using traffic_cont run hb.1 hz.1 hz.2 {p} F
  have cost := localCost.const_mul (2*k/(l^2*length p^2))
  have h := intervalIntegral.integral_mono_on hz.1
    ((trades.intervalIntegrable_of_Icc hz.1).const_mul c) (heat.add cost)
    (fun q _ => heat_price (u q) ne cp lp size)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add heat cost,
    intervalIntegral.integral_const_mul] at h
  have whole := intervalIntegral.integral_mono_interval le_rfl hz.1 hz.2.le
    (Eventually.of_forall fun q => Brocot.inputSquares_nn (u q) p) step
  exact h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left whole (by positivity)).trans
    (reserve p ne)))

end
end APulso.CutFlow.Trade
