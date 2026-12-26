import APulso.Nine

/-! Before the edit both forces are identically zero. Even the signed
impulse on the whole *remaining* interval will be zero in every row. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set MeasureTheory Real DrivenRows
noncomputable section

variable {b ε : ℝ}

def coord (t : ℝ) := 4*t-3

/-- Two opposite lobes on [1/2,1] with zero slopes at both ends. -/
def balanced (b t : ℝ) := b * coord t * (max 0 (1 - coord t ^ 2)) ^ 2

def balanced' (b t : ℝ) :=
  4*b * max 0 (1 - coord t ^ 2) * (max 0 (1 - coord t ^ 2) - 4 * coord t ^ 2)

private theorem square_pos_part (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y)^2) (2 * max 0 x) x := by
  have sq (y : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2 * y) y := by
    simpa using (hasDerivAt_id' y).fun_pow 2
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_left h.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht using by simp [max_eq_left (le_of_lt ht)]
  · rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · exact fun t ht => by simp [max_eq_left (show t ≤ 0 from ht)]
      · simp
    · apply (show HasDerivAt (fun t : ℝ => t^2) 0 0 by simpa using sq 0).hasDerivWithinAt.congr
      · exact fun t ht => by simp [max_eq_right (show 0 ≤ t from ht)]
      · simp
  · rw [max_eq_right h.le]
    apply (sq x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht using by simp [max_eq_right (le_of_lt ht)]

private theorem coord_deriv (t : ℝ) : HasDerivAt coord 4 t := by
  convert! (((hasDerivAt_id' t).const_mul 4).sub_const 3) using 1
  ring

theorem balanced_deriv (b t : ℝ) : HasDerivAt (balanced b) (balanced' b t) t := by
  have dx := coord_deriv t
  have d := (dx.const_mul b).mul
    ((square_pos_part _).comp t ((dx.fun_pow 2).const_sub 1))
  convert! d using 1
  simp only [balanced', Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem balanced_cont (b : ℝ) : Continuous (balanced' b) := by
  unfold balanced' coord
  fun_prop

private theorem continuous_a (b : ℝ) : Continuous (balanced b) :=
  continuous_iff_continuousAt.mpr fun t => (balanced_deriv b t).continuousAt

theorem balanced_prefix (b : ℝ) {t : ℝ} (ht : t ≤ 1/2) :
    balanced b t = 0 ∧ (balanced' b + balanced b) t = 0 := by
  have h : 1 - coord t ^ 2 ≤ 0 := by
    have : coord t ≤ -1 := by unfold coord; linarith
    nlinarith
  simp [balanced, balanced', max_eq_left h]

theorem balanced_end (b : ℝ) : balanced b 1 = 0 ∧ (balanced' b + balanced b) 1 = 0 := by
  norm_num [balanced, balanced', coord]

private theorem range_coord {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    |coord t| ≤ 1 := by rw [abs_le]; unfold coord; constructor <;> linarith [ht.1, ht.2]

private theorem range_sq {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    coord t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (range_coord ht) 2

private def primitive (b t : ℝ) := -(b/24) * (1 - coord t ^ 2)^3

private theorem primitive_deriv (b : ℝ) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    HasDerivAt (primitive b) (balanced b t) t := by
  have d := (((coord_deriv t).fun_pow 2).const_sub 1).fun_pow 3
  convert! d.const_mul (-(b/24)) using 1
  simp only [balanced, max_eq_right (sub_nonneg.mpr (range_sq ht)), Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  ring

theorem balanced_impulse (b : ℝ) : (∫ t in (1/2:ℝ)..1, (balanced' b + balanced b) t) = 0 := by
  have c := (continuous_a b).intervalIntegrable (1/2:ℝ) 1 (μ := volume)
  have d := (balanced_cont b).intervalIntegrable (1/2:ℝ) 1 (μ := volume)
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add d c,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => balanced_deriv b t) d,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive b) _ c,
    (balanced_end b).1, (balanced_prefix b le_rfl).1]
  · norm_num [primitive, coord]
  · rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
    exact fun _ ht => primitive_deriv _ ht

theorem balanced_rows (p : Wave.Mode) (b : ℝ) (k : Lattice) :
    (∫ t in (1/2:ℝ)..1, (Wave.cosine p ((balanced' b + balanced b) t)).val k) = 0 := by
  simp only [Wave.cosine_scaled p ((balanced' b + balanced b) _), Pi.smul_apply]
  rw [intervalIntegral.integral_smul_const, balanced_impulse, zero_smul]

private theorem amplitude (hb : 0 < b) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    |balanced b t| ≤ b := by
  have h := range_sq ht
  rw [balanced, max_eq_right (sub_nonneg.mpr h), abs_mul, abs_mul, abs_of_pos hb,
    show |(1 - coord t ^ 2)^2| = (1 - coord t ^ 2)^2 from abs_of_nonneg (sq_nonneg _)]
  have cap : (1 - coord t ^ 2)^2 ≤ 1 := by
    nlinarith [sq_nonneg (coord t)]
  exact (mul_le_of_le_one_right (by positivity) cap).trans (mul_le_of_le_one_right hb.le
    (range_coord ht))

private theorem derivative_bound (hb : 0 < b) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    |balanced' b t| ≤ 16*b := by
  have h := range_sq ht
  have h₀ := sub_nonneg.mpr h
  rw [balanced', max_eq_right h₀, abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_pos (by positivity : 0 < 4*b)]
  have slope : |1 - coord t ^ 2 - 4 * coord t ^ 2| ≤ 4 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (coord t)]
  exact (mul_le_mul (mul_le_of_le_one_right (by positivity)
      (sub_le_self 1 (sq_nonneg _))) slope (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem balanced_mass (hb : 0 < b) :
    (∫ t in (0:ℝ)..1, |(balanced' b + balanced b) t|) ≤ 17*b/2 := by
  have cf := ((balanced_cont b).add (continuous_a b)).abs
  have zero : (∫ t in (0:ℝ)..1/2, |(balanced' b + balanced b) t|) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      exact fun _ ht => by simp [(balanced_prefix b ht.2).2])]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 (1/2))
    (cf.intervalIntegrable _ _), zero, zero_add]
  calc
    _ ≤ ∫ _t in (1/2:ℝ)..1, 17*b := by
      apply intervalIntegral.integral_mono_on (by norm_num) (cf.intervalIntegrable _ _)
        intervalIntegrable_const
      intro t ht
      exact (abs_add_le _ _).trans ((add_le_add (derivative_bound hb ht)
        (amplitude hb ht)).trans_eq (by ring))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem primitive_integral (b : ℝ) :
    (∫ t in (1/2:ℝ)..1, -primitive b t) = b/105 := by
  let Q t := b/96 * (coord t - coord t ^ 3 + 3/5 * coord t ^ 5 - 1/7 * coord t ^ 7)
  have d (t : ℝ) : HasDerivAt Q (-primitive b t) t := by
    have h := coord_deriv t
    have dq := (((h.sub (h.fun_pow 3)).add ((h.fun_pow 5).const_mul (3/5))).sub
      ((h.fun_pow 7).const_mul (1/7))).const_mul (b/96)
    convert! dq using 1
    simp only [primitive, Nat.cast_ofNat, Nat.reduceSub]
    ring
  have c : Continuous (fun t => -primitive b t) := by unfold primitive coord; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable _ _)]
  unfold Q coord
  ring

/-- The early and late lobes have equal area. The heat weight favors
the late one. Integration by parts leaves a strictly positive integral. -/
theorem balanced_response (hb : 0 < b) :
    b/1260 ≤ response 2 (1/2) 1 (input (balanced b) (1/2)) := by
  let w t := exp (t-3/2) / 4
  have cw : Continuous w := by unfold w; fun_prop
  have dw (t : ℝ) : HasDerivAt w (w t) t := by
    simpa only [w, mul_one] using (((hasDerivAt_id' t).sub_const (3/2)).exp.div_const 4)
  have d : ∀ t ∈ uIcc (1/2:ℝ) 1, HasDerivAt (primitive b) (balanced b t) t := by
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
    exact fun _ ht => primitive_deriv _ ht
  have zero : primitive b 1 = 0 ∧ primitive b (1/2) = 0 := by norm_num [primitive,coord]
  have eq : response 2 (1/2) 1 (input (balanced b) (1/2)) =
      ∫ t in (1/2:ℝ)..1, w t * balanced b t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [input, w]
    rw [show t-3/2 = 2 * (t-1) + -(t-1/2) by ring, exp_add]
    ring
  rw [eq, intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => dw x) d
    (cw.intervalIntegrable _ _) ((continuous_a b).intervalIntegrable _ _),
    zero.1,zero.2,mul_zero,mul_zero,sub_zero,zero_sub,← intervalIntegral.integral_neg]
  have cp : Continuous (primitive b) := by unfold primitive coord; fun_prop
  calc
    b/1260 = 1/12 * (∫ t in (1/2:ℝ)..1, -primitive b t) := by rw [primitive_integral]; ring
    _ ≤ _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul cp.neg).intervalIntegrable _ _)
        ((cw.mul cp).neg.intervalIntegrable _ _)
      intro t ht
      rw [← mul_neg]
      have bound : 1/3 ≤ exp (t-3/2) := by
        apply le_trans _ (exp_le_exp.mpr (show -1 ≤ t-3/2 by linarith [ht.1]))
        rw [one_div,exp_neg]
        exact (inv_le_inv₀ (by norm_num) (exp_pos _)).mpr exp_one_lt_three.le
      have h := sub_nonneg.mpr (range_sq ht)
      exact mul_le_mul_of_nonneg_right (by unfold w; linarith only [bound])
        (by change 0 ≤ -primitive b t; unfold primitive; rw [neg_mul, neg_neg]; positivity)

theorem balanced_feedback (hb : 0 < b) (he : |ε| ≤ 1/128) :
    feedbackCost (balanced b) ε (1/2) 1 ≤ b/2040 := by
  have ci : Continuous (input (balanced b) (1/2)) :=
    (Continuous.mul (by fun_prop) (continuous_a b)).div_const 4
  have total : (∫ t in (1/2:ℝ)..1, |input (balanced b) (1/2) t|) ≤ b/8 := by
    calc
      _ ≤ ∫ _t in (1/2:ℝ)..1, b/4 := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (ci.abs.intervalIntegrable _ _) intervalIntegrable_const
        intro t ht
        rw [input, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (by norm_num : (0:ℝ)<4)]
        exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
          (exp_le_one_iff.mpr (by linarith [ht.1]))).trans (amplitude hb ht)) (by norm_num)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [feedbackCost, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  apply le_trans (mul_le_mul_of_nonneg_left total (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_right he hb.le]

theorem balanced_budget (hb : 0 < b) (small : b ≤ 1/32) (he : |ε| ≤ 1/128) :
    3 * ((∫ t in (0:ℝ)..1, |(balanced' b + balanced b) t|) + |ε|) < 1 := by
  linarith only [balanced_mass hb, small, he]

/-- Identical quiet prefix, zero impulse on the whole interval following
the kick, and unequal fresh readings for every such intervention. -/
theorem balanced_separation (hb : 0 < b) (small : b ≤ 1/32) (ne : ε ≠ 0) (he : |ε| ≤ 1/128) :
    Separation (balanced b) (balanced' b + balanced b) (1/2) 1 ε := by
  have h0 := (balanced_prefix b (by norm_num : (0:ℝ) ≤ 1/2)).1
  have h1 := (balanced_end b).1
  apply rotate_signed (balanced_deriv b) (balanced_cont b) h0 h1 (by norm_num) (by norm_num)
    ne _ (by linarith) ((balanced_feedback hb he).trans_lt
      (lt_of_lt_of_le (by linarith only [hb]) (balanced_response hb)))
  have x := x_arc (balanced b) (balanced' b) (balanced_deriv b) 0 1
  have cont := x_force (balanced b) (balanced' b) (balanced_deriv b) (balanced_cont b)
  obtain ⟨m,hm,h⟩ := exists_between (balanced_budget hb small he)
  have reserve := x.reserve_of_budget (r := |ε|) (m := 1-m) (by norm_num) cont.continuousOn
    (by rw [observable_at_zero _ (rest h0).1]
        simp only [ux,Wave.cosine_size,xLength,xNorm,inv_one,one_mul,mul_one]
        linarith only [hm])
  rw [observable_at_zero _ (rest h1).1, mul_one] at reserve
  exact lt_of_lt_of_le (by linarith only [reserve,h])
    (x.weight_suffix (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num))

end
end APulso.Nine
