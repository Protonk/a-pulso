import APulso.Drawdown

/-! At a rising instant a fixed fraction of the squared slope already
lies below a frequency proportional to that slope. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl
open scoped InnerProductSpace
noncomputable section

def bandWeight (N : ℕ) (q : Lattice) : ℝ :=
  if length q ≤ N then length q ^ 2 else 0

theorem bandWeight_bounds (N : ℕ) (q : Lattice) :
    0 ≤ bandWeight N q ∧ bandWeight N q ≤ length q ^ 2 := by
  unfold bandWeight
  split <;> simp [sq_nonneg]

def bandSlope (N : ℕ) (u : State) := meter (bandWeight N) u

def bandGain (N : ℕ) (u : State) :=
  transfer (bandWeight N) u - dissipation (bandWeight N) u

theorem bandGain_sum (N : ℕ) (u : State) :
    HasSum (fun q => bandWeight N q * gain u q) (bandGain N u) := by
  refine (((transfer_summable (bandWeight_bounds N) u).hasSum).sub
    (dissipation_summable (bandWeight_bounds N) u).hasSum).congr_fun ?_
  intro q
  simp only [gain,rowWork,mul_sub,mul_assoc]

theorem bandSlope_sum (N : ℕ) (u : State) :
    HasSum (fun q => bandWeight N q * ‖u.val q‖ ^ 2) (bandSlope N u) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun q => mul_nonneg (bandWeight_bounds N q).1
    (sq_nonneg _)) ?_ (squares u 1 (by decide)).summable
  intro q
  rw [profile,pow_one,mul_pow]
  exact mul_le_mul_of_nonneg_right (bandWeight_bounds N q).2 (sq_nonneg _)

theorem bandSlope_le (N : ℕ) (u : State) : bandSlope N u ≤ slopeSize u := by
  apply hasSum_le _ (bandSlope_sum N u) (squares u 1 (by decide))
  intro q
  rw [profile,pow_one,mul_pow]
  exact mul_le_mul_of_nonneg_right (bandWeight_bounds N q).2 (sq_nonneg _)

theorem band_tail (N : ℕ) (u : State) :
    (N:ℝ)^2 * (slopeSize u - bandSlope N u) ≤ loss u := by
  rw [loss_eq]
  apply hasSum_le _ (((squares u 1 (by decide)).sub (bandSlope_sum N u)).mul_left
    ((N:ℝ)^2)) (squares u 2 (by decide))
  intro q
  simp only [profile,pow_one,mul_pow,bandWeight]
  split
  · rw [sub_self,mul_zero]; positivity
  · rename_i h
    rw [zero_mul,sub_zero,← mul_assoc, sq (length q ^ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_not_ge h) 2) (sq_nonneg _)) (sq_nonneg _)

/-- Cauchy–Schwarz against the differentiated input, with the factors
D and Y inserted before summation so no division is needed. -/
private theorem paired_bound (u : State) :
    2 * loss u * slopeSize u * production u ≤ loss u ^ 2 * slopeSize u +
      slopeSize u ^ 2 * (16 * loss u * wiener u.val ^ 2) := by
  let B := bilinear u.val u.val
  have h : Summable (fun k => profile 1 B k ^ 2) :=
    lower_order (nonlinear_legal u).1 (by decide : 1 ≤ 3)
      (bilinear_regular u.property.1.1 u.property.1.1
        (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)
        (lower_order u.property.1.1 (by decide : 4 ≤ 5) u.property.2))
  have d : 0 ≤ loss u := by rw [loss_eq]; positivity
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have hw : ∀ k : Lattice, 0 ≤ length k ^ 2 ∧ length k ^ 2 ≤ length k ^ 2 :=
    fun _ => ⟨sq_nonneg _, le_rfl⟩
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_left (nonlinear_slope u) (sq_nonneg (slopeSize u))) _)
  apply hasSum_le _ ((transfer_summable hw u).hasSum.mul_left (2 * loss u * slopeSize u))
    (((squares u 1 (by decide)).mul_left (loss u ^ 2)).add
      (h.hasSum.mul_left (slopeSize u ^ 2)))
  intro k
  have cap : (inner ℂ (u.val k) (B k)).re ≤ ‖u.val k‖ * ‖B k‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm ..)
  have sq := sq_nonneg (loss u * ‖u.val k‖ - slopeSize u * ‖B k‖)
  change 2 * loss u * slopeSize u * (length k ^ 2 * (inner ℂ (u.val k) (B k)).re) ≤ _
  simp only [profile,pow_one,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left cap
    (show 0 ≤ 2 * loss u * slopeSize u * length k ^ 2 by positivity),
    mul_nonneg (sq_nonneg (length k)) sq]

theorem rising_loss {u : State} (rise : loss u < production u) :
    loss u ≤ (2496 * slopeSize u)^2 * slopeSize u := by
  have d : 0 ≤ loss u := by rw [loss_eq]; positivity
  have y : 0 < slopeSize u := by
    by_contra! no
    have e : slopeSize u = 0 := no.antisymm (sq_nonneg _)
    have h := drawdown_bound u
    rw [e] at h
    linarith
  rcases d.eq_or_lt with h|h
  · rw [← h]; positivity
  have a : loss u ≤ 16 * wiener u.val ^ 2 * slopeSize u := by
    apply le_of_mul_le_mul_left _ (mul_pos h y)
    linarith only [paired_bound u, mul_le_mul_of_nonneg_left rise.le
      (show 0 ≤ 2 * loss u * slopeSize u by positivity)]
  have b := a.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wiener_interpolation u) (by norm_num : (0:ℝ) ≤ 16)) y.le)
  have c := pow_le_pow_left₀ d b 2
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt d,mul_pow,Real.sq_sqrt y.le] at c
  apply le_of_mul_le_mul_left _ h
  linarith only [c]

theorem rising_band {N : ℕ} (hn : 0 < N) {u : State} (rise : loss u < production u)
    (small : slopeSize u ≤ (N:ℝ)/16384) : slopeSize u / 2 ≤ bandSlope N u := by
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have bound : (2496 * slopeSize u)^2 ≤ ((N:ℝ)/2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have b := (band_tail N u).trans ((rising_loss rise).trans (mul_le_mul_of_nonneg_right bound y))
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  linarith only [b, mul_nonneg (sq_nonneg (N:ℝ)) y]

end
end APulso.Brocot
