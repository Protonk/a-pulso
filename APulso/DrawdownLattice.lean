import APulso.BrocotMixed

/-! Use the two shell bounds on either side of the ratio of the
second and first Sobolev sizes. The zero mode is always absent. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Finset
noncomputable section

private theorem weighted_sum (u : State) (S : Finset Lattice) (j : ℕ) (hj : j ≤ 5)
    {C : ℝ} (bound : (∑ k ∈ S, ((length k ^ j)⁻¹) ^ 2) ≤ C) :
    (∑ k ∈ S, ‖u.val k‖) ^ 2 ≤ C * sizeAt j u.val ^ 2 := by
  have eq (k : Lattice) : ‖u.val k‖ = (length k ^ j)⁻¹ * profile j u.val k := by
    by_cases h : k = 0
    · simp [h,u.property.1.1,profile]
    have nz := pow_ne_zero j (zero_lt_one.trans_le (frequency_gap h)).ne'
    exact (inv_mul_cancel_left₀ nz _).symm
  have hs := squares u j hj
  have nn := (sum_nonneg (s := S) fun k _ => sq_nonneg ((length k ^ j)⁻¹)).trans bound
  simp_rw [eq]
  exact (sum_mul_sq_le_sq_mul_sq S _ _).trans
    (mul_le_mul bound ((hs.summable.sum_le_tsum S fun _ _ => sq_nonneg _).trans hs.tsum_eq.le)
      (by positivity) nn)

private theorem cut_bound (u : State) (N : ℕ) (hN : 0 < N) :
    wiener u.val ^ 2 ≤ 52 * ((N:ℝ) * slopeSize u + loss u / N) := by
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have d : 0 ≤ loss u := by rw [loss_eq]; positivity
  have w : 0 ≤ wiener u.val := tsum_nonneg fun _ => norm_nonneg _
  apply (Real.le_sqrt w (by positivity)).mp
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro S
  have low := weighted_sum u (S ∩ cube N) 1 (by decide) (C := 26*N) (by
    simp only [pow_one]
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun k _ _ => sq_nonneg _)).trans (low_sum N))
  have high := weighted_sum u (S \ cube N) 2 (by decide) (C := 26/(N:ℝ)) (by
    simpa only [inv_pow,← pow_mul,one_div,show 2 * 2 = 4 by decide] using
      high_sum N hN (S \ cube N) (fun k hk => (mem_sdiff.mp hk).2))
  rw [← sum_inter_add_sum_sdiff S (cube N)]
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [loss_eq]
  unfold slopeSize
  simp only [div_eq_mul_inv] at high ⊢
  linarith only [low,high,sq_nonneg ((∑ k ∈ S ∩ cube N, ‖u.val k‖) -
    (∑ k ∈ S \ cube N, ‖u.val k‖))]

private theorem slope_le_loss (u : State) : slopeSize u ≤ loss u := by
  rw [loss_eq]
  apply hasSum_le _ (squares u 1 (by decide)) (squares u 2 (by decide))
  intro k
  by_cases h : k = 0
  · simp [h,profile,u.property.1.1]
  have hl : 1 ≤ length k := frequency_gap h
  unfold profile
  gcongr
  all_goals norm_num

theorem wiener_interpolation (u : State) :
    wiener u.val ^ 2 ≤ 156 * Real.sqrt (slopeSize u) * Real.sqrt (loss u) := by
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have d := y.trans (slope_le_loss u)
  rcases y.eq_or_lt with h|h
  · have z (k : Lattice) : ‖u.val k‖ = 0 := by
      have s : HasSum (fun p => ‖u.val p‖ ^ 2) (energy u) := by
        simpa [profile,energy_eq] using squares u 0 (by decide)
      have row := (s.summable.le_tsum k (fun _ _ => sq_nonneg _)).trans
        (s.tsum_eq.le.trans (SlowMode.loss u))
      change ‖u.val k‖ ^ 2 ≤ slopeSize u at row
      nlinarith
    simp [wiener,z,← h]
  have yp := Real.sqrt_pos.mpr h
  let r := Real.sqrt (loss u) / Real.sqrt (slopeSize u)
  have lo : 1 ≤ r := (one_le_div yp).mpr (Real.sqrt_le_sqrt (slope_le_loss u))
  let N := ⌈r⌉₊
  have left : r ≤ (N:ℝ) := Nat.le_ceil _
  have right : (N:ℝ) < r+1 := Nat.ceil_lt_add_one (zero_le_one.trans lo)
  have np : 0 < (N:ℝ) := zero_lt_one.trans_le (lo.trans left)
  have ll := (div_le_iff₀ yp).mp left
  have rr := (le_div_iff₀ yp).mp (show (N:ℝ) ≤
      2 * Real.sqrt (loss u) / Real.sqrt (slopeSize u) by
    rw [mul_div_assoc]; change (N:ℝ) ≤ 2*r; linarith)
  have small := mul_le_mul_of_nonneg_right rr yp.le
  have big := mul_le_mul_of_nonneg_left ll (Real.sqrt_nonneg (loss u))
  rw [← sq,Real.sq_sqrt d] at big
  have high : loss u / N ≤ Real.sqrt (slopeSize u) * Real.sqrt (loss u) :=
    (div_le_iff₀ np).mpr (by linarith only [big])
  rw [mul_assoc,← sq,Real.sq_sqrt y] at small
  linarith only [cut_bound u N (Nat.cast_pos.mp np),small,high]

end
end APulso.Brocot
