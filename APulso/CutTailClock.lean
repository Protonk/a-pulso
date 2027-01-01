import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A short interval ending before T. Integrating the work bound
uses a fourth root of the time remaining. -/

namespace APulso.CutFlow
open Real Set
noncomputable section

private theorem root_drop {x y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) (cap : x-y ≤ d^2) :
    √x - √y ≤ d := by
  rw [sub_le_iff_le_add]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith only [cap, Real.sq_sqrt hy, mul_nonneg hd (Real.sqrt_nonneg y)]⟩

private theorem tail_primitive (B K T q : ℝ) (hq : q < T) :
    HasDerivAt (fun t => -4*B * √(√(T-t)) + K*t)
      (B / (√(T-q) * √(√(T-q))) + K) q := by
  have pos := sub_pos.mpr hq
  have rt := Real.sqrt_pos.mpr pos
  have d := (((hasDerivAt_id' q).const_sub T).sqrt pos.ne').sqrt rt.ne'
  refine ((d.const_mul (-4*B)).add ((hasDerivAt_id' q).const_mul K)).congr_deriv ?_
  field_simp
  ring

/-- The comparison is continuous on each attained interval. -/
theorem tail_clock_cont (B K : ℝ) {T z y : ℝ} (lt : y < T) :
    ContinuousOn (fun q => B / (√(T-q) * √(√(T-q))) + K) (Icc z y) := by
  have c : ContinuousOn (fun q => √(T-q)) (Icc z y) :=
    (continuousOn_const.sub continuousOn_id).sqrt
  refine (continuousOn_const.div (c.mul c.sqrt) ?_).add continuousOn_const
  intro q hq
  have rt := Real.sqrt_pos.mpr (sub_pos.mpr (hq.2.trans_lt lt))
  exact mul_ne_zero rt.ne' (Real.sqrt_pos.mpr rt).ne'

/-- Use at most R⁻² units of time. The fourth root drops by at
most 1/√R, even if the later date is very close to T. -/
theorem tail_clock (A K : ℝ) (na : 0 ≤ A) (nk : 0 ≤ K) {T z y R : ℝ}
    (le : z ≤ y) (lt : y < T) (hr : 1 ≤ R) (short : y-z ≤ 1/R^2) :
    R * (∫ q in z..y, (A / √R) / (√(T-q) * √(√(T-q))) + K) ≤ 4*A + K := by
  have pos := zero_lt_one.trans_le hr
  have cont := tail_clock_cont (z := z) (A / √R) K lt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q hq => tail_primitive (A / √R) K T q
      (((uIcc_of_le le) ▸ hq : q ∈ Icc z y).2.trans_lt lt)) (cont.intervalIntegrable_of_Icc le)]
  have root : √(T-z) - √(T-y) ≤ 1/R := by
    apply root_drop (sub_pos.mpr lt).le (by positivity)
    rw [div_pow,one_pow]
    linarith only [short]
  have drop : √(√(T-z)) - √(√(T-y)) ≤ 1/√R := by
    apply root_drop (Real.sqrt_nonneg _) (by positivity)
    rw [div_pow,one_pow,Real.sq_sqrt pos.le]
    exact root
  have time : R * (y-z) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hr (by decide : 2 ≠ 0))
      (sub_nonneg.mpr le))
    rwa [mul_comm, ← le_div_iff₀ (by positivity)]
  have work := mul_le_mul_of_nonneg_left drop (by positivity : 0 ≤ R * (4*(A / √R)))
  rw [show R * (4*(A / √R)) * (1/√R) = 4*A by
    field_simp
    rw [Real.sq_sqrt pos.le, mul_comm]] at work
  linarith only [work, mul_le_mul_of_nonneg_left time nk]

end
end APulso.CutFlow
