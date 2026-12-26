import APulso.EraseUnique

/-! Lower bound for the work of the feedback when one measured
amplitude stays away from zero. -/

namespace APulso.Feedback
open Real

private theorem loss_nonneg {a b d : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (bound : d ≤ √a) :
    -(4 / d * (a-b)^2) ≤ (a-b)*(controller a - controller b) := by
  have work : 0 ≤ d * (a-b)^2 := mul_nonneg hd.le (sq_nonneg _)
  simp only [controller,drift,sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ha)]
  field_simp
  rcases le_total 0 b with hb|hb
  · rw [sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hb)]
    have eq : (√a + √b) * (√a - √b) = a-b := by
      nlinarith only [sq_sqrt ha,sq_sqrt hb]
    have nn : 0 ≤ (a-b) * (√a - √b) := by
      rw [← eq,mul_assoc,← sq]
      positivity
    have h := mul_le_mul_of_nonneg_right (bound.trans (le_add_of_nonneg_right (sqrt_nonneg b))) nn
    rw [mul_left_comm (√a + √b),eq] at h
    linarith only [work,h,sq_nonneg (a-b)]
  · rw [sqrt_eq_zero_of_nonpos hb]
    have h : d * (√a + √(-b)) ≤ 2 * (a-b) := by
      apply (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ √a + √(-b))).trans
      nlinarith only [sq_sqrt ha, sq_sqrt (neg_nonneg.mpr hb), sq_nonneg (√a - √(-b)), ha, hb]
    linarith only [work,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hb.trans ha))]

/-- A lower bound on the square root of just one absolute amplitude
controls the possible loss, even if the other amplitude changes sign. -/
theorem controller_loss {a b d : ℝ} (hd : 0 < d) (bound : d ≤ Real.sqrt |a|) :
    -(4 / d * (a-b)^2) ≤ (a-b)*(controller a - controller b) := by
  rcases le_total 0 a with ha|ha
  · exact loss_nonneg hd ha (by rwa [abs_of_nonneg ha] at bound)
  rw [abs_of_nonpos ha] at bound
  have odd (x : ℝ) : controller (-x) = -controller x := by
    simp only [controller,drift,neg_neg]
    ring
  have h := loss_nonneg (b := -b) hd (neg_nonneg.mpr ha) bound
  rw [odd, odd] at h
  linarith only [h]

end APulso.Feedback
