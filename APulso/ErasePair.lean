import APulso.EraseSignal

/-! The same two coefficients close the wave and its force, in both
orientations. The heights in the two replays have opposite signs. -/

namespace APulso.Erase
open Set Real Filter MeasureTheory
noncomputable section

def pair (d r : ℝ) (w : ℝ → ℝ → ℝ) :=
  mix (r * remnant 0) (r * remnant d) (w d) (w 0)

def field (d r : ℝ) :=
  combine (r * remnant 0) (r * remnant d) (R d) (R 0)

variable {d t : ℝ}

theorem pair_system (hd : 0 ≤ d) (r : ℝ) :
    System (pair d r wave) (pair d r drive) (field d r) :=
  (system hd).combine (system le_rfl) _ _

theorem closed (hd : 0 ≤ d) (r : ℝ) (ht : d+1 ≤ t) :
    pair d r wave t = 0 ∧ pair d r drive t = 0 ∧ ∀ j, field d r j t = 0 := by
  have h : 0+1 ≤ t := by linarith
  have no : t ∉ Ioo d (d+1) := fun u => u.2.not_ge ht
  have no' : t ∉ Ioo 0 (0+1) := fun u => u.2.not_ge h
  simp only [pair,mix,wave_late hd ht,wave_late le_rfl h,drive_off hd no,drive_off le_rfl no',
    field,combine,off hd no,off le_rfl no',mul_zero,sub_zero,and_true,forall_const]
  ring

theorem between (hd : 1 < d) {r : ℝ} (hr : 0 < r) :
    pair d r wave 1 < 0 := by
  have h : 0 ≤ d := by linarith
  rw [pair,mix,wave_early h (by norm_num) hd.le,wave_late le_rfl (by norm_num),
    mul_zero,zero_sub]
  have := remnant_pos h
  have := remnant_pos (le_refl 0)
  have := pp 1
  exact neg_neg_of_pos (by positivity)

theorem heights (hd : 0 ≤ d) (r : ℝ) (ht : d+1 ≤ t) :
    height (field d r) t = r * contrast d lift ∧
    displacement (pair d r wave) t = r * contrast d impulse := by
  have h : 0+1 ≤ t := by linarith
  constructor
  · rw [field,(system hd).height_linear (system le_rfl),height_late hd ht,height_late le_rfl h,
      contrast]
    ring
  have lin (c e : ℝ) :
      displacement (mix c e (wave d) (wave 0)) t =
        c * displacement (wave d) t - e * displacement (wave 0) t := by
    unfold displacement mix
    rw [intervalIntegral.integral_sub (f := fun x => c * wave d x) (g := fun x => e * wave 0 x)
      ((continuous_const.mul (wave_cont hd)).intervalIntegrable _ _)
      ((continuous_const.mul (wave_cont le_rfl)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [pair,lin,displacement_late hd ht,displacement_late le_rfl h,
    wave_late hd ht,wave_late le_rfl h,contrast]
  ring

theorem prescribe :
    ∀ᶠ d in atTop, 1 < d ∧ ∀ L : ℝ, 0 < L → ∃ r, 0 < r ∧
      r * contrast d lift < 0 ∧ 0 < r * contrast d impulse ∧
      r * contrast d impulse - r * contrast d lift = L := by
  filter_upwards [opposite] with d hd
  obtain ⟨h,a,b⟩ := hd
  refine ⟨h,?_⟩
  intro L hL
  have p := sub_pos.mpr (lt_trans a b)
  refine ⟨_,div_pos hL p,mul_neg_of_pos_of_neg (div_pos hL p) a,mul_pos (div_pos hL p) b,?_⟩
  rw [← mul_sub,div_mul_cancel₀ _ p.ne']

theorem changes_sign (hd : 1 < d) {r : ℝ} (hr : 0 < r) (up : 0 < r * contrast d impulse) :
    pair d r wave 1 < 0 ∧ ∃ t ∈ Ioo 0 (d+1), 0 < pair d r wave t := by
  have h : 0 ≤ d := by linarith
  refine ⟨between hd hr,?_⟩
  by_contra! bad
  rw [← (heights h r le_rfl).2] at up
  apply up.not_ge
  unfold displacement
  rw [← neg_nonneg,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg (by linarith : 0 ≤ d+1)
  intro t ht
  apply neg_nonneg.mpr
  rcases ht.1.eq_or_lt with e|lo
  · rw [← e,(pair_system h r).start]
  rcases ht.2.eq_or_lt with e|hi
  · rw [e,(closed h r le_rfl).1]
  exact bad t ⟨lo,hi⟩

end
end APulso.Erase
