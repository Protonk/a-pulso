import APulso.Excursion

/-! Two amplitude profiles for the same pair of background excursions.
The sine-squared pulse has an exact suffix action. The smaller signed
loop resets at the edit and cancels the total applied impulse row by row. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.GlobalControl Real Set
noncomputable section

def pulse (t : ℝ) := sin (π*t) ^ 2
def pulse' (t : ℝ) := 2 * sin (π*t) * (cos (π*t) * π)

theorem pulse_deriv (t : ℝ) : HasDerivAt pulse (pulse' t) t := by
  have h := ((hasDerivAt_id' t).const_mul π).sin.pow 2
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
  exact h

theorem pulse_cont : Continuous pulse' := by unfold pulse'; fun_prop

theorem pulse_zero : pulse 0 = 0 := by simp [pulse]

theorem pulse_one : pulse 1 = 0 := by simp [pulse]

theorem pulse_half : pulse (1/2) = 1 := by
  rw [pulse, mul_one_div, sin_pi_div_two, one_pow]

theorem pulse_nonneg (t : ℝ) (_ht : t ∈ Icc (1/2) 1) : 0 ≤ pulse t := sq_nonneg _

theorem pulse_pos : ∃ t ∈ Icc (1/2:ℝ) 1, 0 < pulse t :=
  ⟨1/2, left_mem_Icc.mpr (by norm_num), pulse_half.symm ▸ zero_lt_one⟩

theorem pulse_bound (t : ℝ) (_ht : t ∈ Icc (1/2) 1) : |pulse t| ≤ 1 := by
  rw [pulse, abs_of_nonneg (sq_nonneg _)]
  exact sin_sq_le_one _

theorem pulse_action : (∫ t in (1/2:ℝ)..1, pulse t ^ 2) = 3/16 := by
  simp only [pulse, ← pow_mul, show 2 * 2 = (2+2 : ℕ) from rfl]
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ (2+2)) pi_ne_zero,
    mul_one_div, mul_one, integral_sin_pow 2, integral_sin_sq, smul_eq_mul]
  norm_num
  field_simp
  ring

theorem x_pulse_weight : arcWeight (ux pulse) (1/2) 1 = exp (-(3/16)) := by
  simp only [arcWeight, ux, Wave.cosine_wiener, xNorm, mul_one, sq_abs, pulse_action]

def loop (b t : ℝ) := -b * sin (2*π*t)
def loop' (b t : ℝ) := -b * (cos (2*π*t) * (2*π))

theorem loop_deriv (b t : ℝ) : HasDerivAt (loop b) (loop' b t) t := by
  have h := ((hasDerivAt_id' t).const_mul (2*π)).sin.const_mul (-b)
  simp only [mul_one] at h
  exact h

theorem loop_cont (b : ℝ) : Continuous (loop' b) := by unfold loop'; fun_prop

theorem loop_zero (b : ℝ) : loop b 0 = 0 := by simp [loop]

theorem loop_one (b : ℝ) : loop b 1 = 0 := by simp [loop]

theorem loop_half (b : ℝ) : loop b (1/2) = 0 := by
  rw [loop, show 2*π*(1/2) = π by ring, sin_pi, mul_zero]

variable {b ε : ℝ}

theorem loop_nonneg (hb : 0 < b) (t : ℝ) (ht : t ∈ Icc (1/2) 1) : 0 ≤ loop b t := by
  rw [loop, neg_mul, ← mul_neg, ← sin_sub_pi]
  apply mul_nonneg hb.le
  apply sin_nonneg_of_nonneg_of_le_pi
  · linarith only [mul_le_mul_of_nonneg_left ht.1 pi_pos.le]
  · linarith only [mul_le_mul_of_nonneg_left ht.2 pi_pos.le]

theorem loop_peak (b : ℝ) : loop b (3/4) = b := by
  rw [loop, show 2*π*(3/4) = π/2+π by ring, sin_add_pi, sin_pi_div_two, neg_mul_neg, mul_one]

theorem loop_pos (hb : 0 < b) : ∃ t ∈ Icc (1/2:ℝ) 1, 0 < loop b t :=
  ⟨3/4, by norm_num, by rw [loop_peak]; exact hb⟩

private theorem loop_size (hb : 0 < b) (t : ℝ) : |loop b t| ≤ b := by
  rw [loop, abs_mul, abs_neg, abs_of_pos hb]
  exact mul_le_of_le_one_right hb.le (abs_sin_le_one _)

theorem loop_bound (hb : 0 < b) (small : b ≤ 1/32) (t : ℝ) (_ht : t ∈ Icc (1/2) 1) :
    |loop b t| ≤ 1 :=
  (loop_size hb t).trans (small.trans (by norm_num))

/-- Both the derivative and the velocity have zero signed integral
over the full cycle. -/
theorem loop_impulse (b : ℝ) : (∫ t in (0:ℝ)..1, (loop' b + loop b) t) = 0 := by
  have c : Continuous (loop b) := continuous_iff_continuousAt.mpr fun t =>
    (loop_deriv b t).continuousAt
  have deriv := (loop_cont b).intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume)
  have osc : (∫ t in (0:ℝ)..1, loop b t) = 0 := by
    unfold loop
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left sin (show 2*π ≠ 0 by positivity),
      mul_zero, mul_one, integral_sin, cos_zero, cos_two_pi, sub_self, smul_zero, mul_zero]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add deriv (c.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => loop_deriv b x) deriv,
    loop_one, loop_zero, osc, sub_zero, add_zero]

private theorem cosine_impulse (p : Wave.Mode) (b : ℝ) (k : Sobolev.Lattice) :
    (∫ t in (0:ℝ)..1, (Wave.cosine p ((loop' b + loop b) t)).val k) = 0 := by
  simp only [Wave.cosine_scaled p ((loop' b + loop b) _), Pi.smul_apply]
  rw [intervalIntegral.integral_smul_const, loop_impulse, zero_smul]

theorem x_loop_impulse (b : ℝ) (k : Sobolev.Lattice) :
    (∫ t in (0:ℝ)..1, (ux (loop' b + loop b) t).val k) = 0 :=
  cosine_impulse xMode b k

theorem y_loop_impulse (b : ℝ) (k : Sobolev.Lattice) :
    (∫ t in (0:ℝ)..1, (uy (loop' b + loop b) t).val k) = 0 :=
  cosine_impulse yMode b k

/-- The crude bound π ≤ 4 suffices even after reserving the edit. -/
theorem loop_mass (hb : 0 < b) : (∫ t in (0:ℝ)..1, |(loop' b + loop b) t|) ≤ 9*b := by
  have c : Continuous (loop b) := continuous_iff_continuousAt.mpr fun t =>
    (loop_deriv b t).continuousAt
  calc
    _ ≤ ∫ _ in (0:ℝ)..1, 9*b := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (((loop_cont b).add c).abs.intervalIntegrable _ _) intervalIntegrable_const
      intro t _
      have hd : |loop' b t| ≤ b * (2*4) := by
        rw [loop', abs_mul, abs_neg, abs_of_pos hb, abs_mul, abs_of_pos (show 0 < 2*π by positivity)]
        apply mul_le_mul_of_nonneg_left _ hb.le
        exact (mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)).trans
          (mul_le_mul_of_nonneg_left pi_le_four (by norm_num))
      exact (abs_add_le _ _).trans ((add_le_add hd (loop_size hb t)).trans_eq (by ring))
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, one_smul]

theorem x_loop_budget (hb : 0 < b) (small : b ≤ 1/32) (he : |ε| ≤ 1/32) :
    3 * ((∫ t in (0:ℝ)..1, minusOne (ux (loop' b + loop b) t).val) + |ε|) < 1 := by
  simp only [ux, Wave.cosine_size, xLength, xNorm, inv_one, one_mul, mul_one]
  linarith only [loop_mass hb, small, he]

theorem y_loop_budget (hb : 0 < b) (small : b ≤ 1/32) (he : |ε| ≤ 1/32) :
    3 * ((∫ t in (0:ℝ)..1, minusOne (uy (loop' b + loop b) t).val) + |ε|) < 1 := by
  simp only [uy, Wave.cosine_size, yLength, yNorm, inv_one, one_mul, mul_one]
  linarith only [loop_mass hb, small, he]

end
end APulso.Nine
