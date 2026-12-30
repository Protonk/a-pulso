import APulso.CutPeakTail
import APulso.LinePeak

/-! The dyadic envelope tends to zero. Hence each sufficiently high
output has a small rate of work, uniformly in the date and the row. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime TerminalRows Set MeasureTheory Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T δ : ℝ}

/-- The exceptional finite set is independent of the date. -/
theorem out_small (h : Run u g s T) (pos : 0 < δ) :
    ∃ G : Finset Lattice, ∀ q ∈ Ico s T, ∀ p ∉ G, ‖out (u q) {p}‖ ≤ δ := by
  obtain ⟨d,env⟩ := LinePeak.exists_envelope h
  let M := RelayLate.reserve (u s) g s T
  have lim : Tendsto (fun n => 4 * M * Real.sqrt (d n)) atTop (𝓝 0) := by
    simpa using env.summable.tendsto_atTop_zero.sqrt.const_mul (4*M)
  obtain ⟨N,small⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds pos))
  refine ⟨cube ⌊(2:ℝ)^N⌋₊, fun q hq p hp => ?_⟩
  have far : (2:ℝ)^N < length p := lt_of_not_ge fun low =>
    hp ((mem_cube p _).mpr (Nat.le_floor ((radius_le p).trans low)))
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans far.le) (by norm_num : (1:ℝ) < 2)
  have hn : N ≤ n := by
    by_contra! lt
    exact hi.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) lt).trans far.le)
  rw [pow_succ'] at hi
  have scale := env.row q hq n p lo hi
  rw [Nat.mul_comm 2 n, pow_mul, ← mul_pow] at scale
  have row : length p * ‖(u q).val p‖ ≤ 2 * Real.sqrt (d n) :=
    (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le scale) zero_le_two)
  have nn : 0 ≤ M := (energy_nn _).trans (h.energy_le hq)
  rw [out, Finset.sum_singleton, norm_neg, LineWork.work, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have raw := (norm_inner_le_norm (𝕜 := ℝ) ((u q).val p)
    (bilinear (u q).val (u q).val p)).trans
    (mul_le_mul_of_nonneg_left ((Trip.nonlinear _ _).trans
      (mul_le_mul_of_nonneg_left (h.energy_le hq) (norm_nonneg _))) (norm_nonneg _))
  refine le_trans ?_ (small n hn).le
  change 2 * _ ≤ 4 * M * Real.sqrt (d n)
  linarith only [raw, mul_le_mul_of_nonneg_right row nn]

/-- The finite selection may depend on all three dates. The first term
pays for a fixed exceptional list, and each additional row costs δ. -/
theorem peak_card_small (h : Run u g s T) (pos : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : Finset Lattice, ∀ r t b, s ≤ t → t < b → b < T →
      (∑ p ∈ H, peakRow u r t b p) ≤ (C + δ * H.card) * (b-t) := by
  obtain ⟨G,small⟩ := out_small h pos
  obtain ⟨C,nn,fixed⟩ := peak_fixed h G
  refine ⟨C,nn,fun H r t b st tb bt => ?_⟩
  have low : (∑ p ∈ H ∩ G, peakRow u r t b p) ≤ C * (b-t) :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ => peakRow_nn ..)).trans (fixed r t b st tb bt)
  have high (p : Lattice) (hp : p ∈ H \ G) : peakRow u r t b p ≤ δ * (b-t) := by
    apply (peakRow_le ..).trans
    apply max_le _ (mul_nonneg pos.le (sub_nonneg.mpr tb.le))
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr tb.le)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le tb.le]
    exact fun q hq => small q ⟨st.trans hq.1.le,hq.2.trans_lt bt⟩ p (Finset.mem_sdiff.mp hp).2
  rw [← Finset.sum_inter_add_sum_sdiff H G, add_mul]
  apply add_le_add low
  refine (Finset.sum_le_sum high).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ δ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) pos.le) (sub_nonneg.mpr tb.le)

end
end APulso.CutFlow
