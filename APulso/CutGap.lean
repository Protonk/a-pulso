import APulso.CutPeakCount

/-! A recurring upper bound on (T-t)² Y(t)³ rules out a terminal
energy gap, where Y is the squared slope. A positive lower bound on
√(T-t) Y(t) at arbitrarily late dates already rules out a join. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T : ℝ}

/-- Outside the cube, the middle square bounds the whole row peak.
The first omitted radius is at least N+1, even for the zero cube. -/
private theorem peak_outside_cube (u : ℝ → State) (r t b : ℝ) (F : Finset Lattice) (N : ℕ) :
    (∑ p ∈ F \ cube N, peakRow u r t b p) ≤ Brocot.slopeSize (u t) / ((N:ℝ)+1)^2 := by
  have sq := Brocot.squares (u t) 1 (by decide)
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) ((sq.summable.sum_le_tsum (F \ cube N)
    (fun _ _ => sq_nonneg _)).trans_eq sq.tsum_eq)
  intro p hp
  have far : N < radius p := lt_of_not_ge fun low =>
    (Finset.mem_sdiff.mp hp).2 ((mem_cube p N).mpr low)
  have dist : (N:ℝ)+1 ≤ length p := le_trans (by exact_mod_cast far) (radius_le p)
  have row : peakRow u r t b p ≤ ‖(u t).val p‖^2 :=
    max_le ((min_le_right ..).trans ((min_le_left ..).trans
      (sub_le_self _ (sq_nonneg _)))) (sq_nonneg _)
  rw [profile,pow_one,mul_pow,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) dist 2) row (peakRow_nn ..) (sq_nonneg _)

/-- First fix the cube and the middle date, then let the closing
date tend to T. The coefficient of the cubic cost can be made
arbitrarily small, at the expense of the constant C. -/
theorem peak_end_cube (run : Run u g s T) {δ : ℝ} (pos : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ico s T, ∀ t ∈ Ioo r T, ∀ N : ℕ,
      peakEnd u r t T ≤ (C + δ*(N:ℝ)^3)*(T-t) + Brocot.slopeSize (u t) / ((N:ℝ)+1)^2 := by
  obtain ⟨C,nn,low⟩ := peak_card_small run (show 0 < δ/27 by positivity)
  refine ⟨C+δ/27,by positivity,fun r hr t ht N => ?_⟩
  have card : ((cube N).card : ℝ) ≤ 1 + 27*(N:ℝ)^3 := by
    rw [card_cube]
    push_cast
    rcases Nat.eq_zero_or_pos N with eq|hn
    · norm_num [eq]
    have one : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
    linarith only [pow_le_pow_left₀ (by positivity)
      (show 2*(N:ℝ)+1 ≤ 3*N by linarith only [one]) 3]
  apply le_of_tendsto (peak_end_limit run hr ht)
  filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb
  apply Real.tsum_le_of_sum_le (peakRow_nn u r t b)
  intro F
  rw [← Finset.sum_inter_add_sum_sdiff F (cube N)]
  apply add_le_add _ (peak_outside_cube u r t b F N)
  refine (low _ r t b (hr.1.trans ht.1.le) hb.1 hb.2).trans (mul_le_mul ?_
    (sub_le_sub_right hb.2.le t) (sub_nonneg.mpr hb.1.le) (by positivity))
  have count := (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_right
    (s₁ := F) (s₂ := cube N)))).trans card
  linarith only [mul_le_mul_of_nonneg_left count pos.le]

/-- Taking N equal to the integer part of √(Y/ε) bounds the omitted
energy by ε while keeping τ N³ bounded. -/
private theorem choose_cube {Y τ B ε : ℝ} (nn : 0 ≤ Y) (pos : 0 < ε)
    (bound : τ^2 * Y^3 ≤ B) :
    ∃ N : ℕ, Y / ((N:ℝ)+1)^2 ≤ ε ∧ τ * (N:ℝ)^3 ≤ Real.sqrt (B / ε^3) := by
  let N := ⌊Real.sqrt (Y/ε)⌋₊
  have lo : (N:ℝ)^2 ≤ Y/ε :=
    (Real.le_sqrt (Nat.cast_nonneg N) (by positivity)).mp (Nat.floor_le (Real.sqrt_nonneg _))
  have hi : Y/ε ≤ ((N:ℝ)+1)^2 := (Real.sqrt_le_iff.mp (Nat.lt_floor_add_one _).le).2
  refine ⟨N,(div_le_iff₀ (by positivity)).mpr ?_,Real.le_sqrt_of_sq_le ?_⟩
  · linarith only [(div_le_iff₀ pos).mp hi]
  rw [le_div_iff₀ (by positivity)]
  have small := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ pos).mp lo) 3
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left small (sq_nonneg τ)).trans bound)
  exact le_of_eq (by ring)

/-- Even a sequence of attained dates with bounded (T-t)² Y(t)³
suffices for strong convergence of the unweighted coefficients. -/
theorem gap_of_slope_cube (run : Run u g s T) {B : ℝ}
    (upper : ∃ᶠ t in 𝓝[<] T, (T-t)^2 * Brocot.slopeSize (u t)^3 ≤ B) :
    TerminalMass.gap u g s T = 0 := by
  refine le_antisymm (le_of_not_gt fun gap => ?_) run.gap_nonneg
  let ε := TerminalMass.gap u g s T / 4
  have pos : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,hd,pay⟩ := exists_pos_mul_lt pos (Real.sqrt (B / ε^3))
  obtain ⟨C,_,cap⟩ := peak_end_cube run hd
  have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have z : Tendsto (fun t => C*(T-t)) (𝓝[<] T) (𝓝 0) := by
    simpa using (idt.const_sub T).const_mul C
  have hs := left_mem_Ico.mpr run.lt
  have large := (peak_limit run hs).eventually (lt_mem_nhds
    (show 3*ε < TerminalMass.gap u g s T by unfold ε; linarith only [gap]))
  obtain ⟨t,bound,ht,small,big⟩ := (upper.and_eventually
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT run.lt)).and
      ((z.eventually (gt_mem_nhds pos)).and large))).exists
  obtain ⟨N,tail,count⟩ := choose_cube (Y := Brocot.slopeSize (u t)) (sq_nonneg _) pos bound
  have cost := (mul_le_mul_of_nonneg_right count hd.le).trans_lt pay
  linarith only [cap s hs t ht N,tail,cost,small,big]

/-- With a positive gap the squared slope must eventually exceed
every fixed multiple of 1/(T-t)^(2/3). -/
theorem slope_cube_of_gap (run : Run u g s T) (gap : 0 < TerminalMass.gap u g s T) :
    Tendsto (fun t => (T-t)^2 * Brocot.slopeSize (u t)^3) (𝓝[<] T) atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  have high : ¬ ∃ᶠ t in 𝓝[<] T, (T-t)^2 * Brocot.slopeSize (u t)^3 ≤ B :=
    fun upper => gap.ne' (gap_of_slope_cube run upper)
  exact (not_frequently.mp high).mono fun _ ht => (lt_of_not_ge ht).le

/-- In particular a positive gap forces divergence on the scale
that controls the matched rate. -/
theorem scaled_slope_of_gap (run : Run u g s T) (gap : 0 < TerminalMass.gap u g s T) :
    Tendsto (fun t => Real.sqrt (T-t) * Brocot.slopeSize (u t)) (𝓝[<] T) atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  have high := (slope_cube_of_gap run gap).eventually (eventually_gt_atTop (Real.sqrt (T-s) * M^3))
  filter_upwards [Ico_mem_nhdsLT run.lt,high] with t ht large
  refine le_of_not_gt fun small => large.not_ge ?_
  have nn : 0 ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t) :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_left ht.1 T))
    (pow_le_pow_left₀ nn small.le 3) (by positivity) (Real.sqrt_nonneg _))
  rw [mul_pow, ← mul_assoc, ← pow_succ', show 3+1 = 2*2 by decide, pow_mul,
    Real.sq_sqrt (sub_nonneg.mpr ht.2.le)]

/-- An upper bound at the reciprocal square-root rate of the squared
slope therefore leaves no terminal energy gap. -/
theorem gap_of_slope (run : Run u g s T) {M : ℝ}
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M) :
    TerminalMass.gap u g s T = 0 := by
  refine le_antisymm (le_of_not_gt fun gap => ?_) run.gap_nonneg
  have high := (scaled_slope_of_gap run gap).eventually (eventually_gt_atTop M)
  obtain ⟨_,big,small⟩ := (high.and upper).exists
  exact big.not_ge small

/-- A positive lower bound at the same rate, even on a sequence,
prevents joining. This conclusion needs no information about the gap. -/
theorem no_join_of_slope (run : Run u g s T) {c : ℝ} (hc : 0 < c)
    (lower : ∃ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t)) :
    ¬ Joins u g s T := by
  rintro ⟨v,eq,arc⟩
  obtain ⟨B,cap⟩ := isCompact_Icc.bddAbove_image arc.slope_cont
  have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have z : Tendsto (fun t => Real.sqrt (T-t) * B) (𝓝[<] T) (𝓝 0) := by
    simpa using (idt.const_sub T).sqrt.mul_const B
  obtain ⟨t,large,small,ht⟩ := (lower.and_eventually ((z.eventually (gt_mem_nhds hc)).and
    (eventually_mem_set.mpr (Ico_mem_nhdsLT run.lt)))).exists
  rw [← eq ht] at large
  exact small.not_ge (large.trans (mul_le_mul_of_nonneg_left
    (cap (mem_image_of_mem _ (Ico_subset_Icc_self ht))) (Real.sqrt_nonneg _)))

end
end APulso.CutFlow
