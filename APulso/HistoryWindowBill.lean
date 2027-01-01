import APulso.HistoryWindow

/-! Sum the charge for the new allowance before the band is selected.
The opening velocity is taken at a single low-slope date. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open Brocot TerminalRows Set MeasureTheory Real Finset
noncomputable section

variable {u g : ℝ → State} {s b₀ T a b l A ε P δ : ℝ} {V B C : Lattice → ℝ}
    {k : ℕ}

private theorem mix_window (run : Run u g s T) (hb : Allowance B)
    (sa : s ≤ a) (ab : a ≤ b) (bt : b < T) (F : Finset Lattice) (P δ : ℝ)
    (small : ∀ (v : State) (G : Finset Lattice),
      (∑ i ∈ G, (length i * mixCost B v i)^2 / max P (length i)) ≤ δ * slopeSize v) :
    (∑ i ∈ F, length i ^ 2 / max P (length i) * (∫ w in a..b, mixCost B (u w) i^2)) ≤
      δ * (∫ w in a..b, slopeSize (u w)) := by
  let X (i) (w) := length i ^ 2 / max P (length i) * mixCost B (u w) i^2
  have live : b ∈ Ico s T := ⟨sa.trans ab,bt⟩
  have each (i) (_ : i ∈ F) : IntervalIntegrable (X i) volume a b :=
    ((((mixCost_cont run live hb i).pow 2).mono
      (Icc_subset_Icc_left sa)).intervalIntegrable_of_Icc ab).const_mul _
  have all : IntervalIntegrable (fun w => ∑ i ∈ F, X i w) volume a b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have major := (((run.arc b live).slope_cont.mono
    (Icc_subset_Icc_left sa)).intervalIntegrable_of_Icc (μ := volume) ab).const_mul δ
  have point (w) (_ : w ∈ Icc a b) : (∑ i ∈ F, X i w) ≤ δ * slopeSize (u w) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (small (u w) F)
    intro i _
    unfold X
    ring
  have le := intervalIntegral.integral_mono_on ab all major point
  rw [intervalIntegral.integral_finsetSum each] at le
  simpa only [X,intervalIntegral.integral_const_mul] using le

/-- Use the fixed slope of B, a single opening slope and a small
multiple of the dissipation over the full window. -/
theorem window_weightedSlope (run : Run u g s T) (hb : Allowance B) (hc : Allowance C)
    (sa : s ≤ a) (ab : a ≤ b) (bt : b < T) (pp : 0 < P)
    (small : ∀ (v : State) (G : Finset Lattice),
      (∑ i ∈ G, (length i * mixCost B v i)^2 / max P (length i)) ≤ δ * slopeSize v)
    (bill : ∀ i, ε*C i^2 ≤ windowCost u B a b l i) :
    ε * weightedSlope P C ≤
      (4 * (∑' i, (length i * B i)^2) + 3 * slopeSize (u a)) / P +
        6/l^2 * (δ * (∫ w in a..b, slopeSize (u w))) := by
  apply le_of_tendsto ((hc.weightedSlope_sum pp).mul_left ε)
  refine Filter.Eventually.of_forall fun F => ?_
  have amp := amplitude_slope (u a)
  have base := (hb.slope.sum_le_tsum F (fun i _ => sq_nonneg _))
  have height := (amp.summable.sum_le_tsum F (fun i _ => sq_nonneg _)).trans_eq amp.tsum_eq
  refine le_trans ?_ (add_le_add
    (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left base (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left height (by norm_num : (0:ℝ) ≤ 3))) pp.le)
    (mul_le_mul_of_nonneg_left (mix_window run hb sa ab bt F P δ small) (by positivity : 0 ≤ 6/l^2)))
  rw [mul_sum,mul_sum,← sum_add_distrib,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have due := mul_le_mul_of_nonneg_left (bill i)
    (show 0 ≤ length i^2 / max P (length i) from div_nonneg (sq_nonneg _) (pp.le.trans (le_max_left ..)))
  rw [windowCost] at due
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_left (by positivity) pp (le_max_left P (length i))) le_rfl)
  convert due using 1 <;> ring

end
end APulso.CutFlow
