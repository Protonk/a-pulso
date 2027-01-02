import APulso.Payoff

/-! The numerical part of passing on agreement between watches.
The spatial estimates giving the price and the finite menu are
in docs/announce.md. A refusal to certify is inconclusive. -/

namespace APulso.WatchEnvelope
open Real
noncomputable section

/-- The largest old reply lies between m and (513/512)m. A kick
on the old menu gives at least 509/512 of the old discount p. -/
structure Opening (p m : ℝ) : Prop where
  pos : 0 < p
  lower : (509/512)*p ≤ (513/512)*m
  upper : m ≤ p

/-- This number can be rational even for an irrational discount. -/
def threshold (m : ℝ) := (61/64)*m

/-- The report clears the threshold with its whole error bar. -/
def Accept (m y : ℝ) : Prop := threshold m + threshold m / 512 < y

variable {p m a v y : ℝ}

/-- No approximation of the younger velocity is required for soundness. -/
theorem safe (old : Opening p m) (cap : v ≤ p * exp (-a))
    (err : |y - v| ≤ threshold m / 512) (yes : Accept m y) : a < 1/16 := by
  have gap : (16/17)*p < threshold m := by
    unfold threshold
    linarith only [old.pos, old.lower]
  have good : threshold m < v := by
    unfold Accept at yes
    linarith only [yes, (abs_le.mp err).2]
  by_contra! h
  have cost : 17/16 ≤ exp a := by linarith only [h, add_one_le_exp a]
  have cheap : exp (-a) ≤ 16/17 := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos a)]
    linarith only [cost]
  linarith only [gap, good, cap, mul_le_mul_of_nonneg_left cheap old.pos.le]

/-- In the guaranteed part of the interval, a good candidate from
the same menu clears the threshold for every allowed rounding. -/
theorem accepts (old : Opening p m) (small : a ≤ 1/32)
    (near : (509/512)*(p * exp (-a)) ≤ v)
    (err : |y - v| ≤ threshold m / 512) : Accept m y := by
  have cheap : 31/32 ≤ exp (-a) := by linarith only [small, add_one_le_exp (-a)]
  have lo := mul_le_mul_of_nonneg_left cheap old.pos.le
  have low := (abs_le.mp err).1
  unfold Accept threshold at *
  linarith only [old.pos, old.upper, lo, near, low]

/-- The integrated crossing estimate leaves room for the test. -/
theorem crossing : (1:ℝ)/16 < (32/9)*log (384/377) := by
  have h := log_le_sub_one_of_pos (show 0 < ((384:ℝ)/377)⁻¹ by norm_num)
  rw [log_inv] at h
  norm_num at h
  linarith

end
end APulso.WatchEnvelope
