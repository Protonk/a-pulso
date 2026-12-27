import APulso.SlowMode
import Mathlib.Analysis.Complex.ExponentialBounds

namespace APulso.Trip
open Set Real

theorem gain {ε : ℝ} (he : 0 < ε) (a b : ℝ → ℝ) (ha : a 0 = ε) (hb : b 0 = 0)
    (ac : ContinuousOn a (Icc 0 (1/8))) (bc : ContinuousOn b (Icc 0 (1/8)))
    (rates : ∀ t ∈ Ico 0 (1/8), ∃ x y, HasDerivWithinAt a x (Ici t) t ∧
      HasDerivWithinAt b y (Ici t) t ∧ 4 * exp (-4*t) * b t - ε/10 ≤ x + a t ∧
      17*ε*exp (-5*t) ≤ y + 5*b t) : 11/10*ε < a (1/8) := by
  choose! x y dx dy hx hy using rates
  have low (t : ℝ) (ht : t ∈ Ico 0 (1/8)) : 17*ε*t*exp (-5*t) ≤ b t := by
    have e := SlowMode.decrease ht.1 (f := fun r => 17*ε*r - exp (5*r)*b r)
      (d := fun r => 17*ε - exp (5*r)*(y r + 5*b r))
      ((by fun_prop : Continuous (fun r : ℝ => 17*ε*r)).continuousOn.sub
        ((by fun_prop : Continuous (fun r : ℝ => exp (5*r))).continuousOn.mul
          (bc.mono (Icc_subset_Icc_right ht.2.le))))
      (fun r hr => by
        have h := dy r ⟨hr.1,hr.2.trans ht.2⟩
        convert! ((hasDerivAt_id' r).const_mul (17*ε)).hasDerivWithinAt.sub
          (((hasDerivAt_id' r).const_mul 5).exp.hasDerivWithinAt.mul h) using 1
        ring)
      (fun r hr => by
        have h := mul_le_mul_of_nonneg_left (hy r ⟨hr.1,hr.2.trans ht.2⟩) (exp_pos (5*r)).le
        rw [neg_mul,exp_neg,← mul_assoc,mul_comm (exp _),mul_assoc, mul_inv_cancel₀
          (exp_pos _).ne',mul_one] at h
        exact sub_nonpos.mpr h)
    rw [hb,mul_zero,mul_zero,sub_zero,sub_nonpos] at e
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (b t)]
    exact e
  let f := fun t : ℝ => ε*(1+(17/16)*(1-(1+8*t)*exp (-8*t)) - (1/10)*(exp t-1))
  have e := SlowMode.decrease (by norm_num : (0:ℝ) ≤ 1/8) (f := fun t => f t - exp t*a t)
    (d := fun t => 68*ε*t*exp (-8*t) - ε/10*exp t - exp t*(x t+a t))
    ((by unfold f; fun_prop : Continuous f).continuousOn.sub (continuous_exp.continuousOn.mul ac))
    (fun t ht => by
      have id := hasDerivAt_id' t
      have c (z : ℝ) := hasDerivAt_const t z
      have term := ((c 1).add (id.const_mul 8)).mul (id.const_mul (-8)).exp
      have base := (c 1).add (((c 1).sub term).const_mul (17/16))
      have der := (base.sub ((id.exp.sub (c 1)).const_mul (1/10))).const_mul ε
      convert! der.hasDerivWithinAt.sub (id.exp.hasDerivWithinAt.mul (dx t ht)) using 1
      simp only [Pi.add_apply]
      ring)
    (fun t ht => by
      have p := mul_le_mul_of_nonneg_left (hx t ht) (exp_pos t).le
      rw [show exp (-8*t) = exp t * exp (-4*t) * exp (-5*t) by
        rw [← exp_add,← exp_add]; congr 1; ring]
      linarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (low t ht) (by positivity : 0 ≤ 4 * exp (-4*t))) (exp_pos t).le])
  have z : exp (1/8) ≤ 8/7 := by
    rw [← inv_le_inv₀ (by norm_num) (exp_pos _),← exp_neg]
    linarith [add_one_le_exp (-(1/8))]
  have q : exp (-1) ≤ 10/27 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) exp_one_gt_d9.le
  unfold f at e
  rw [ha,show (-8:ℝ)*(1/8) = -1 by norm_num] at e
  norm_num at e
  apply lt_of_mul_lt_mul_left _ (exp_pos (1/8)).le
  nlinarith [mul_le_mul_of_nonneg_right z he.le,mul_le_mul_of_nonneg_right q he.le]

end APulso.Trip
