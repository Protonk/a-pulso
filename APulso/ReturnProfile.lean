import APulso.Signal

/-! Excursions whose force, impulse and direct response all vanish
at the horizon. Two differently weighted integrals retain distinct signs. -/

namespace APulso.Nine
open Set MeasureTheory Real DrivenRows
noncomputable section

variable {b t : ℝ}

private def q (t : ℝ) := (t-1/2)*(1-t)
private def d (t : ℝ) := 3/2 - 2*t
private def m (t : ℝ) := max 0 (q t)

private theorem pos_pow (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y)^n) (n * (max 0 x)^(n-1)) x := by
  have pow (y : ℝ) : HasDerivAt (fun t : ℝ => t^n) (n * y^(n-1)) y := by
    simpa only [mul_one] using (hasDerivAt_id' y).fun_pow n
  have hn₀ : n ≠ 0 := by omega
  have hn₁ : n-1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_left h.le, zero_pow hn₁, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht using by simp [max_eq_left (le_of_lt ht), hn₀]
  · rw [max_self, zero_pow hn₁, mul_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · exact fun t ht => by simp [max_eq_left (show t ≤ 0 from ht),hn₀]
      · simp [hn₀]
    · have h0 : HasDerivAt (fun t : ℝ => t^n) 0 0 := by simpa [hn₁] using pow 0
      apply h0.hasDerivWithinAt.congr
      · exact fun t ht => by simp [max_eq_right (show 0 ≤ t from ht)]
      · simp
  · rw [max_eq_right h.le]
    apply (pow x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht using by simp [max_eq_right (le_of_lt ht)]

private theorem dm (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (fun y => m y ^ n) (n * m t ^ (n-1) * d t) t := by
  have h : HasDerivAt q (d t) t := by
    convert! ((hasDerivAt_id' t).sub_const (1/2)).mul ((hasDerivAt_id' t).const_sub 1) using 1
    unfold d
    ring
  exact (pos_pow n hn _).comp t h

private theorem dd (t : ℝ) : HasDerivAt d (-2) t := by
  convert! ((hasDerivAt_id' t).const_mul 2).const_sub (3/2) using 1
  ring

/-- The fifth power ensures four continuous derivatives at both joins. -/
def returnBump (b t : ℝ) := b * m t ^ 5
def returnBump' (b t : ℝ) := 5*b * m t ^ 4 * d t
def returnBump'' (b t : ℝ) := 5*b * (4 * m t ^ 3 * d t ^ 2 - 2 * m t ^ 4)
private def third (b t : ℝ) := 5*b * (12 * m t ^ 2 * d t ^ 3 - 24 * m t ^ 3 * d t)
private def fourth (b t : ℝ) :=
  5*b * (24 * m t * d t ^ 4 - 144 * m t ^ 2 * d t ^ 2 + 48 * m t ^ 3)

def returnPulse (b t : ℝ) := 4 * (returnBump'' b t + returnBump' b t)
def returnPulse' (b t : ℝ) := 4 * (third b t + returnBump'' b t)
def returnPulse'' (b t : ℝ) := 4 * (fourth b t + third b t)

theorem returnBump_deriv (b t : ℝ) : HasDerivAt (returnBump b) (returnBump' b t) t := by
  convert! (dm 5 (by decide) t).const_mul b using 1
  simp only [returnBump', Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem returnBump'_deriv (b t : ℝ) : HasDerivAt (returnBump' b) (returnBump'' b t) t := by
  convert! ((dm 4 (by decide) t).const_mul (5*b)).mul (dd t) using 1
  simp only [returnBump'', Nat.cast_ofNat, Nat.reduceSub]
  ring

private theorem returnBump''_deriv (b t : ℝ) : HasDerivAt (returnBump'' b) (third b t) t := by
  have h := (((dm 3 (by decide) t).const_mul 4).mul ((dd t).fun_pow 2)).sub
    ((dm 4 (by decide) t).const_mul 2)
  convert! h.const_mul (5*b) using 1
  simp only [third, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem third_deriv (b t : ℝ) : HasDerivAt (third b) (fourth b t) t := by
  have h := (((dm 2 (by decide) t).const_mul 12).mul ((dd t).fun_pow 3)).sub
    (((dm 3 (by decide) t).const_mul 24).mul (dd t))
  convert! h.const_mul (5*b) using 1
  simp only [fourth, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem returnPulse_deriv (b t : ℝ) :
    HasDerivAt (returnPulse b) (returnPulse' b t) t :=
  ((returnBump''_deriv b t).add (returnBump'_deriv b t)).const_mul 4

theorem returnPulse'_deriv (b t : ℝ) :
    HasDerivAt (returnPulse' b) (returnPulse'' b t) t :=
  ((third_deriv b t).add (returnBump''_deriv b t)).const_mul 4

theorem returnPulse_cont (b : ℝ) : Continuous (returnPulse' b) :=
  continuous_iff_continuousAt.mpr fun t => (returnPulse'_deriv b t).continuousAt

theorem returnPulse'_cont (b : ℝ) : Continuous (returnPulse'' b) := by
  unfold returnPulse'' fourth third m q d
  fun_prop

theorem returnPulse_scaling (b t : ℝ) : returnPulse b t = b * returnPulse 1 t := by
  unfold returnPulse returnBump'' returnBump'
  ring

theorem returnPulse'_scaling (b t : ℝ) : returnPulse' b t = b * returnPulse' 1 t := by
  unfold returnPulse' third returnBump''
  ring

theorem returnPulse''_scaling (b t : ℝ) : returnPulse'' b t = b * returnPulse'' 1 t := by
  unfold returnPulse'' fourth third
  ring

private theorem m_zero (ht : t ≤ 1/2) : m t = 0 :=
  max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith))

theorem returnPulse_prefix (b : ℝ) (ht : t ≤ 1/2) :
    returnPulse b t = 0 ∧ (returnPulse' b + returnPulse b) t = 0 := by
  simp [returnPulse, returnPulse', third, returnBump'', returnBump', m_zero ht]

theorem returnPulse'_prefix (b : ℝ) (ht : t ≤ 1/2) :
    returnPulse' b t = 0 ∧ (returnPulse'' b + returnPulse' b) t = 0 := by
  simp [returnPulse', returnPulse'', fourth, third, returnBump'', m_zero ht]

theorem returnPulse_end (b : ℝ) :
    returnPulse b 1 = 0 ∧ (returnPulse' b + returnPulse b) 1 = 0 := by
  simp [returnPulse, returnPulse', third, returnBump'', returnBump', m, q]

theorem returnPulse'_end (b : ℝ) :
    returnPulse' b 1 = 0 ∧ (returnPulse'' b + returnPulse' b) 1 = 0 := by
  simp [returnPulse', returnPulse'', fourth, third, returnBump'', m, q]

private theorem cont {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt

theorem returnPulse_impulse (b : ℝ) :
    (∫ t in (1/2:ℝ)..1, (returnPulse' b + returnPulse b) t) = 0 := by
  let F t := returnPulse b t + 4 * (returnBump' b t + returnBump b t)
  have dF (t : ℝ) : HasDerivAt F ((returnPulse' b + returnPulse b) t) t :=
    (returnPulse_deriv b t).add
      (((returnBump'_deriv b t).add (returnBump_deriv b t)).const_mul 4)
  have c := (returnPulse_cont b).add (cont (returnPulse_deriv b))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t) (c.intervalIntegrable _ _)]
  norm_num [F, (returnPulse_end b).1, (returnPulse_prefix b le_rfl).1, returnBump', returnBump, m, q]

theorem returnPulse'_impulse (b : ℝ) :
    (∫ t in (1/2:ℝ)..1, (returnPulse'' b + returnPulse' b) t) = 0 := by
  have c := (returnPulse'_cont b).add (returnPulse_cont b)
  have dF (t : ℝ) : HasDerivAt (returnPulse' b + returnPulse b)
      ((returnPulse'' b + returnPulse' b) t) t :=
    (returnPulse'_deriv b t).add (returnPulse_deriv b t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t) (c.intervalIntegrable _ _),
    (returnPulse_end b).2, (returnPulse_prefix b le_rfl).2, sub_zero]

/-- Heat response of an amplitude prescribed as four times p' + p. -/
theorem direct_shape {a p r : ℝ → ℝ} (ca : Continuous a) (dp : ∀ x, HasDerivAt p (r x) x)
    (form : ∀ x, a x = 4 * (r x + p x)) (start : p (1/2) = 0) (t : ℝ) :
    response 2 (1/2) t (input a (1/2)) = exp (-(t-1/2)) * p t := by
  let F x := exp (2*(x-t) + -(x-1/2)) * p x
  have dF (x : ℝ) : HasDerivAt F (exp (2*(x-t)) * input a (1/2) x) x := by
    have h := (((hasDerivAt_id' x).sub_const t).const_mul 2).add
      (((hasDerivAt_id' x).sub_const (1/2)).neg)
    convert! (h.exp.mul (dp x)) using 1
    simp only [input, form, Pi.add_apply, Pi.neg_apply, exp_add]
    ring
  have c : Continuous (fun x => exp (2*(x-t)) * input a (1/2) x) := by unfold input; fun_prop
  rw [response, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => dF x) (c.intervalIntegrable _ _)]
  unfold F
  rw [start, mul_zero, sub_zero, sub_self, mul_zero, zero_add]

theorem returnPulse_response (b t : ℝ) :
    response 2 (1/2) t (input (returnPulse b) (1/2)) =
      exp (-(t-1/2)) * returnBump' b t :=
  direct_shape (cont (returnPulse_deriv b)) (returnBump'_deriv b) (fun _ => rfl)
    (by norm_num [returnBump',m,q]) t

theorem returnPulse'_response (b t : ℝ) :
    response 2 (1/2) t (input (returnPulse' b) (1/2)) =
      exp (-(t-1/2)) * returnBump'' b t :=
  direct_shape (returnPulse_cont b) (returnBump''_deriv b) (fun _ => rfl)
    (by norm_num [returnBump'',m,q]) t

theorem returnPulse_cancel (b : ℝ) :
    response 2 (1/2) 1 (input (returnPulse b) (1/2)) = 0 := by
  rw [returnPulse_response]
  simp [returnBump', m, q]

theorem returnPulse'_cancel (b : ℝ) :
    response 2 (1/2) 1 (input (returnPulse' b) (1/2)) = 0 := by
  rw [returnPulse'_response]
  simp [returnBump'', m, q]

theorem returnPulse_mid (b : ℝ) :
    response 2 (1/2) (3/4) (input (returnPulse b) (1/2)) = 0 := by
  norm_num [returnPulse_response, returnBump', d]

theorem returnPulse'_mid (hb : 0 < b) :
    response 2 (1/2) (3/4) (input (returnPulse' b) (1/2)) < 0 := by
  rw [returnPulse'_response]
  apply mul_neg_of_pos_of_neg (exp_pos _)
  unfold returnBump''
  apply mul_neg_of_pos_of_neg (by positivity)
  norm_num [m,q,d]

private theorem by_parts {p p' : ℝ → ℝ} (dp : ∀ x, HasDerivAt p (p' x) x)
    (cp' : Continuous p') (left : p (1/2) = 0) (right : p 1 = 0) (k : ℝ) :
    (∫ x in (1/2:ℝ)..1, exp (k*(x-1)) * (exp (-(x-1/2)) * p' x)) =
      (1-k) * (∫ x in (1/2:ℝ)..1, exp (k*(x-1)) * (exp (-(x-1/2)) * p x)) := by
  let w x := exp (k*(x-1)) * exp (-(x-1/2))
  have dw (x : ℝ) : HasDerivAt w ((k-1) * w x) x := by
    have a := (((hasDerivAt_id' x).sub_const 1).const_mul k).exp
    have c := (((hasDerivAt_id' x).sub_const (1/2)).neg).exp
    convert! a.mul c using 1
    simp only [w, Pi.neg_apply]
    ring
  have cw : Continuous (fun t => (k-1)*w t) := by unfold w; fun_prop
  simp only [← mul_assoc]
  change (∫ x in (1/2:ℝ)..1, w x * p' x) =
    (1-k) * (∫ x in (1/2:ℝ)..1, w x * p x)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => dw x) (fun x _ => dp x)
    (cw.intervalIntegrable _ _) (cp'.intervalIntegrable _ _), right, left]
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- At each weight k the response integral is 1-k times the
corresponding integral of the exponentially damped bump. -/
theorem returnPulse_moment (b k : ℝ) :
    (∫ x in (1/2:ℝ)..1, exp (k*(x-1)) * response 2 (1/2) x (input (returnPulse b) (1/2))) =
      (1-k) * (∫ x in (1/2:ℝ)..1, exp (k*(x-1)) * (exp (-(x-1/2)) * returnBump b x)) := by
  simp only [returnPulse_response]
  exact by_parts (returnBump_deriv b) (cont (returnBump'_deriv b))
    (by norm_num [returnBump, m, q]) (by simp [returnBump, m, q]) k

/-- Passing to the second profile multiplies the moment by 1-k again. -/
theorem returnPulse'_moment (b k : ℝ) :
    (∫ x in (1/2:ℝ)..1, exp (k*(x-1)) * response 2 (1/2) x (input (returnPulse' b) (1/2))) =
      (1-k) * (∫ x in (1/2:ℝ)..1, exp (k*(x-1)) * response 2 (1/2) x
        (input (returnPulse b) (1/2))) := by
  simp only [returnPulse_response, returnPulse'_response]
  exact by_parts (returnBump'_deriv b) (cont (returnBump''_deriv b))
    (by norm_num [returnBump', m, q]) (by simp [returnBump', m, q]) k

private theorem positive_moment (hb : 0 < b) (k : ℝ) :
    0 < ∫ x in (1/2:ℝ)..1, exp (k*(x-1)) * (exp (-(x-1/2)) * returnBump b x) := by
  have c := cont (returnBump_deriv b)
  apply intervalIntegral.integral_pos (by norm_num) (by fun_prop)
  · intro x _
    have h : 0 ≤ m x := le_max_left _ _
    unfold returnBump
    positivity
  · refine ⟨3/4,by norm_num,?_⟩
    have h : 0 < m (3/4) := by norm_num [m,q]
    unfold returnBump
    positivity

theorem returnPulse_pos (hb : 0 < b) :
    0 < ∫ t in (1/2:ℝ)..1, response 2 (1/2) t (input (returnPulse b) (1/2)) := by
  have e := returnPulse_moment b 0
  simp only [zero_mul,exp_zero,one_mul,sub_zero] at e
  rw [e]
  simpa only [zero_mul,exp_zero,one_mul] using positive_moment hb 0

theorem returnPulse'_pos (hb : 0 < b) :
    0 < ∫ t in (1/2:ℝ)..1, response 2 (1/2) t (input (returnPulse' b) (1/2)) := by
  have e := returnPulse'_moment b 0
  simp only [zero_mul,exp_zero,one_mul,sub_zero] at e
  rw [e]
  exact returnPulse_pos hb

theorem returnPulse_weighted_neg (hb : 0 < b) :
    (∫ t in (1/2:ℝ)..1, exp (4*(t-1)) * response 2 (1/2) t (input (returnPulse b) (1/2))) < 0 := by
  rw [returnPulse_moment]
  exact mul_neg_of_neg_of_pos (by norm_num) (positive_moment hb 4)

theorem returnPulse'_weighted_pos (hb : 0 < b) :
    0 < ∫ t in (1/2:ℝ)..1, exp (4*(t-1)) * response 2 (1/2) t (input (returnPulse' b) (1/2)) := by
  rw [returnPulse'_moment]
  exact mul_pos_of_neg_of_neg (by norm_num) (returnPulse_weighted_neg hb)

end
end APulso.Nine
