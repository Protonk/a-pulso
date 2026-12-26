import APulso.EraseTrace
import Mathlib.Analysis.Real.Pi.Bounds

/-! The vertical record of the particle at the origin. Translation
in time costs one heat factor in height, two in the residual. -/

namespace APulso.Erase
open Real Set MeasureTheory
noncomputable section

variable {d t : ℝ}

theorem centre_cont (hd : 0 ≤ d) : Continuous (R d 0) :=
  continuous_iff_continuousAt.mpr fun t => (zero_law hd t).continuousAt

theorem centre_lower (hd : 0 ≤ d) :
    p d * mass 1 ≤ ∫ t in d..d+1, R d 0 t := by
  have eq : (∫ t in d..d+1, R d 0 t) =
      moment d 1 (U d 0 1) + 2 * moment d 3 (U d 1 0) := by
    unfold moment
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro t _
      simp only [R,p,y,neg_mul,one_mul,show -(3*t) = -t + -(2*t) by ring,exp_add]
      ring
    all_goals
      have := (pulse hd 0).cont 1
      have := (pulse hd 1).cont 0
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [eq,(pulse hd 0).parts,one_mul]
  apply le_add_of_le_of_nonneg
  · simpa [p] using lower hd 0 (show (0:ℝ) ≤ 1 by norm_num)
  exact mul_nonneg (by norm_num) ((mul_pos (exp_pos _) (mass_pos _)).le.trans
    (lower hd 1 (by norm_num)))

theorem tail_bound (hd : 0 ≤ d) (ht : 0 ≤ t) :
    ‖tail (R d) t‖ ≤ 8 * (p t ^ 2 * bound 0) := by
  have sm := ((summable_geometric_two.mul_left (4:ℝ)).mul_right (p t ^ 2 * bound 0))
  have c (i : ℕ) : ‖side (R d) (i+1) t‖ ≤ 4 * (1/2)^i * (p t ^ 2 * bound 0) := by
    rw [side_norm]; exact tail_cap hd _ ht
  have sa := Summable.of_nonneg_of_le (fun i => norm_nonneg _) c sm
  apply ((norm_tsum_le_tsum_norm sa).trans (sa.tsum_le_tsum c sm)).trans
  rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

def error := 8 * centreBound + 32 * bound 0

theorem error_pos : 0 < error := by
  have := centre_pos
  have := bound_pos 0
  unfold error
  positivity

theorem estimate (hd : 0 ≤ d) (ht : 0 ≤ t) :
    |reading (R d) t - 2*cos 4 * R d 0 t| ≤ error * p t ^ 2 := by
  have phase_error : |(phase t).re - cos 4| ≤ 4 * p t := by
    rw [phase,Complex.exp_ofReal_mul_I_re]
    apply (abs_cos_sub_cos_le _ _).trans
    rw [X,show 4*(1-p t)-4 = -(4*p t) by ring,abs_neg,abs_of_pos (mul_pos
      (by norm_num) (pp _))]
  have other : |(phase t * tail (R d) t).re| ≤ 8 * (p t ^ 2 * bound 0) := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact tail_bound hd ht
  have e : reading (R d) t - 2*cos 4 * R d 0 t =
      2 * (((phase t).re - cos 4) * R d 0 t) + 4 * (phase t * tail (R d) t).re := by
    simp [reading,Complex.mul_re]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul phase_error (centre_cap hd ht)
    (abs_nonneg _) (mul_pos (by norm_num) (pp _)).le) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left other (by norm_num : (0:ℝ) ≤ 4))).trans
  unfold error
  exact le_of_eq (by ring)

theorem phase_neg : cos 4 < 0 :=
  cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_lt_four]) (by linarith [pi_gt_three])

theorem blue_estimate (hd : 0 ≤ d) :
    lift d ≤ 2 * cos 4 * (p d * mass 1) + error * p d ^ 2 := by
  let u := fun t => 2 * cos 4 * R d 0 t
  have cu : Continuous u := continuous_const.mul (centre_cont hd)
  have bd (t : ℝ) (ht : t ∈ uIoc d (d+1)) :
      ‖reading (R d) t - u t‖ ≤ error * p d ^ 2 := by
    rw [uIoc_of_le (by linarith : d ≤ d+1)] at ht
    apply (estimate hd (hd.trans ht.1.le)).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pp t).le
      (exp_le_exp.mpr (neg_le_neg ht.1.le)) _) error_pos.le
  have e := intervalIntegral.norm_integral_le_of_norm_le_const bd
  rw [intervalIntegral.integral_sub ((system hd).read_cont.intervalIntegrable _ _)
    (cu.intervalIntegrable _ _),Real.norm_eq_abs] at e
  have a := (le_abs_self _).trans e
  unfold u at a
  rw [intervalIntegral.integral_const_mul,show d+1-d = 1 by ring,abs_one,mul_one] at a
  unfold lift
  linarith only [a,mul_le_mul_of_nonpos_left (centre_lower hd)
    (show 2*cos 4 ≤ 0 by linarith [phase_neg])]


/-- For a closed original wave this impulse is also the displacement
in the parallel experiment. -/
def impulse (d : ℝ) := ∫ t in d..d+1, drive d t

theorem gold_estimate (hd : 0 ≤ d) : 2 * (p d * mass 1) ≤ impulse d := by
  have c := continuous_iff_continuousAt.mpr fun t => (y_der hd t).continuousAt
  have c₀ := (pulse hd 0).cont 2
  have c₁ := (pulse hd 1).cont 1
  have c₂ := (pulse hd 1).cont 0
  have c₃ := (pulse hd 0).cont 0
  have cd : Continuous (dy d) := by unfold dy; fun_prop
  have eq : impulse d =
      2 * (∫ t in d..d+1, p t * dy d t) + 16 * moment d 3 (U d 0 0) := by
    unfold impulse moment
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro t _
      simp only [drive,flux,p,show (-3:ℝ)*t = -t + -2*t by ring,exp_add]
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have ci : Continuous (fun t => -p t) := cp.neg
  rw [eq,intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => dp t)
    (fun t _ => y_der hd t) (ci.intervalIntegrable _ _) (cd.intervalIntegrable _ _)]
  have z (x : ℝ) (hx : x ∉ Ioo d (d+1)) : y d x = 0 := by
    simp [y,(pulse hd _).off _ _ hx]
  simp only [z d (by simp),z (d+1) (by simp),mul_zero,sub_zero,neg_mul,
    intervalIntegral.integral_neg,sub_neg_eq_add,zero_add]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (centre_lower hd) (by norm_num))
    (mul_nonneg (by norm_num) ((mul_pos (exp_pos _) (mass_pos _)).le.trans
      (lower hd 0 (by norm_num))))

def displacement (a : ℝ → ℝ) (t : ℝ) := ∫ x in 0..t, a x

theorem wave_cont (hd : 0 ≤ d) : Continuous (wave d) :=
  continuous_iff_continuousAt.mpr fun t => (wave_der hd t).continuousAt

theorem displacement_late (hd : 0 ≤ d) (ht : d+1 ≤ t) :
    displacement (wave d) t = impulse d - wave d t := by
  have i := (drive_cont hd).intervalIntegrable (μ := volume)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ => wave_der hd x) ((i 0 t).sub ((wave_cont hd).intervalIntegrable _ _))
  rw [intervalIntegral.integral_sub (i _ _) ((wave_cont hd).intervalIntegrable _ _),
    pulse_integral hd ht (drive_cont hd) (drive_off hd),
    wave_early hd le_rfl hd,sub_zero] at e
  unfold displacement impulse
  linarith


open Filter Topology

/-- The combination which closes the original wave. -/
def contrast (d : ℝ) (v : ℝ → ℝ) := remnant 0 * v d - remnant d * v 0

/-- Any output with a positive first-order term eventually defeats
the second-order cost of closing the original wave. -/
theorem dominates (v : ℝ → ℝ) (L E : ℝ) (pos : 0 < L)
    (h : ∀ d, 0 ≤ d → L * p d - E * p d ^ 2 ≤ v d) :
    ∀ᶠ d in atTop, 0 < contrast d v := by
  let K := remnant 0 * E + 8 * bound 0 * |v 0|
  have limit : Tendsto (fun d => K * p d) atTop (𝓝 0) := by
    simpa [p] using tendsto_exp_neg_atTop_nhds_zero.const_mul K
  have r := remnant_pos (le_refl 0)
  filter_upwards [eventually_ge_atTop 0,limit.eventually_lt_const (mul_pos r pos)] with d hd lt
  have err : remnant d * v 0 ≤ 8 * bound 0 * p d ^ 2 * |v 0| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (remnant_pos hd).le).trans
      (mul_le_mul_of_nonneg_right (remnant_cap hd) (abs_nonneg _))
  have gap := mul_lt_mul_of_pos_right lt (pp d)
  unfold K at gap
  unfold contrast
  linarith only [gap,err,mul_le_mul_of_nonneg_left (h d hd) r.le]

theorem opposite :
    ∀ᶠ d in atTop, 1 < d ∧ contrast d lift < 0 ∧ 0 < contrast d impulse := by
  have up := dominates impulse (2 * mass 1) 0 (mul_pos (by norm_num) (mass_pos _))
    (fun d hd => by linarith only [gold_estimate hd])
  have down := dominates (fun t => -lift t) (-2 * cos 4 * mass 1) error
    (mul_pos (mul_pos_of_neg_of_neg (by norm_num) phase_neg) (mass_pos _))
    (fun d hd => by linarith only [blue_estimate hd])
  filter_upwards [eventually_gt_atTop 1,down,up] with d h k j
  refine ⟨h,?_,j⟩
  unfold contrast at k ⊢
  linarith

end
end APulso.Erase
