import APulso.ThreadTrace
import APulso.ThreadPolynomial
import APulso.ThreadStrip
import Mathlib.Analysis.Real.Pi.Bounds

/-! Reading the blue velocity at the original trough. At switch-off
this particle is within 0.004 of the phase π/2, so even transverse
frequencies contribute only a small fraction of their amplitude. -/

namespace APulso.Thread
open Nine DrivenRows Toromi Toromi.SuccessorProcedure Toromi.TorusSeries
open Set Real
noncomputable section

private theorem positioning :
    |cos (horizontal 0 1)| ≤ 4/1000 ∧ 999/1000 ≤ sin (horizontal 0 1) := by
  have close : |horizontal 0 1 - π/2| ≤ 4/1000 := by
    rw [horizontal,cos_zero,mul_one,zero_add,show (1:ℝ)/2 - 1 = -(1/2) by norm_num,abs_le]
    constructor <;> linarith only [pi_gt_d4,pi_lt_d4,decay_bounds.1,decay_bounds.2]
  refine ⟨?_,?_⟩
  · simpa only [cos_pi_div_two,sub_zero] using
      (abs_cos_sub_cos_le (horizontal 0 1) (π/2)).trans close
  rw [← cos_sub_pi_div_two]
  apply le_trans _ one_sub_sq_div_two_le_cos
  have sq := pow_le_pow_left₀ (abs_nonneg _) close 2
  rw [sq_abs] at sq
  linarith only [sq]

private def ray := Complex.exp (Complex.I * (horizontal 0 1 : ℂ))

private theorem ray_re : ray.re = cos (horizontal 0 1) := by simp [ray,Complex.exp_re]
private theorem ray_im : ray.im = sin (horizontal 0 1) := by simp [ray,Complex.exp_im]

private theorem weighted_error {d : ℤ → ℂ} (sd : Summable d)
    (ev : ∀ m, m%2 = 0 → (d m).im = 0) :
    |(ray * ∑' m, d m).re| ≤ ∑' m, weight m * ‖d m‖ := by
  have p (m : ℤ) : |(ray * d m).re| ≤ weight m * ‖d m‖ := by
    by_cases he : m%2 = 0
    · rw [Complex.mul_re,ev m he,mul_zero,sub_zero,abs_mul,ray_re,weight,if_pos he]
      exact mul_le_mul positioning.1 (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)
    rw [weight,if_neg he,one_mul]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, ray, Complex.norm_exp_I_mul_ofReal, one_mul]
  have sw : Summable (fun m => weight m * ‖d m‖) := by
    refine .of_nonneg_of_le (fun m => (abs_nonneg _).trans (p m)) ?_ sd.norm
    intro m
    exact mul_le_of_le_one_left (norm_nonneg _) (by unfold weight; split <;> norm_num)
  have sr : Summable (fun m => (ray * d m).re) :=
    .of_norm (.of_nonneg_of_le (fun _ => norm_nonneg _) p sw)
  rw [← tsum_mul_left,Complex.re_tsum (sd.mul_left ray)]
  apply (norm_tsum_le_tsum_norm sr.norm).trans
  exact sr.norm.tsum_le_tsum p sw

private theorem direction_sums : Summable direction ∧
    (∑' m, direction m) = -Complex.I + -Complex.I := by
  have off : ∀ m ∉ ({1,-1} : Finset ℤ), direction m = 0 := by
    simp [direction]
  refine ⟨summable_of_ne_finset_zero off, ?_⟩
  rw [tsum_eq_sum off, Finset.sum_pair (by decide : (1:ℤ) ≠ -1)]
  simp [direction]

private theorem true_departure (q : ℝ → State) (m : ℤ) :
    departure (change q a 4) a m 1 =
    exp (1/2) • row (q 1) m - response 1 (1/2) 1 a • direction m := by
  rw [departure, change, x_row, a_one, show (1:ℝ)-1/2 = 1/2 by norm_num]
  simp [Complex.real_smul]
  ring

private theorem error_estimate (q : ℝ → State) (h : Shape (q 1)) :
    |exp (1/2) * (ray * ∑' m, row (q 1) m).re - 2*response 1 (1/2) 1 a*sin (horizontal 0 1)| ≤
      ∑' m, weight m * ‖departure (change q a 4) a m 1‖ := by
  let B := response 1 (1/2) 1 a
  let d := fun m => exp (1/2) • row (q 1) m - B • direction m
  have ev (m) (he : m%2 = 0) : (d m).im = 0 := by
    have e := h.parity m
    rw [(Int.even_iff.mpr he).neg_one_zpow,one_mul] at e
    have f : (row (q 1) m).im = 0 := by
      have g := congrArg Complex.im e
      simp only [Complex.star_def, Complex.conj_im] at g
      linarith
    have hz : direction m = 0 := if_neg (by omega)
    simp only [d,hz,smul_zero,sub_zero,Complex.smul_im,f]
  have sr := (summable_rows (q 1)).of_norm
  have sd := direction_sums.1
  have bound := weighted_error ((sr.const_smul (exp (1/2))).sub (sd.const_smul B)) ev
  rw [(sr.const_smul _).tsum_sub (sd.const_smul _),sr.tsum_const_smul,sd.tsum_const_smul,
    direction_sums.2,mul_sub,mul_smul_comm,mul_smul_comm,Complex.sub_re,
    Complex.smul_re,Complex.smul_re] at bound
  simp_rw [true_departure]
  have p : (ray * (-Complex.I + -Complex.I)).re = 2*sin (horizontal 0 1) := by
    rw [Complex.mul_re,ray_im]
    simp
    ring
  rw [p,smul_eq_mul,smul_eq_mul] at bound
  unfold B at bound
  convert! bound using 2
  ring

/-- The weighted bound tests the actual labelled trough and crest,
including the phase accumulated during transport. -/
theorem lights_of_departure {q : ℝ → State} (hv : Transverse a (a'+a) (1/2) 1 4 q)
    (bound : (∑' m, weight m * ‖departure (change q a 4) a m 1‖) ≤
      2*(999/1000 * response 1 (1/2) 1 a - 42/100)) :
    1 < (velocity (q 1).val 2 (blue q 0 1)).re ∧
    (velocity (q 1).val 2 (blue q π 1)).re < -1 := by
  have h := shape hv (by norm_num)
  have pos : 0 ≤ response 1 (1/2) 1 a := by
    have e := (response_bounds (by norm_num : (1:ℝ)/2 ≤ 1) zero_le_one
      a_cont.continuousOn a_nonneg).1
    rw [displacement,P_one,P_half] at e
    exact le_trans (by simp; positivity) e
  have low := (abs_le.mp ((error_estimate q h).trans bound)).1
  have up : 1 < (velocity (q 1).val 2 (blue q 0 1)).re := by
    rw [blue_trough h]
    change 1 < 2 * (ray * ∑' m, row (q 1) m).re
    have high : exp (1/2) < 1.68 := by
      rw [← neg_neg (1/2:ℝ), exp_neg,inv_lt_comm₀ (exp_pos _) (by norm_num)]
      exact lt_of_lt_of_le (by norm_num) decay_bounds.1
    apply lt_of_mul_lt_mul_left _ (exp_pos (1/2)).le
    linarith only [low, high, mul_le_mul_of_nonneg_left positioning.2 pos]
  have flip := blue_mirror h 0
  rw [sub_zero] at flip
  exact ⟨up,flip.trans_lt (neg_lt_neg up)⟩

end
end APulso.Thread
