import APulso.TallyRectangle

/-! An independent lower bound for the square on the rectangle.
Testing against the reciprocal weight recovers the original receipts. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {F : Finset Lattice} {A G f : Lattice → ℝ → ℝ} {U q v : Lattice → ℝ}
  {W : ℝ → ℝ} {a t b B : ℝ}

private theorem quadratic_test {m c d : ℝ} (dp : 0 < d)
    (test : ∀ x : ℝ, 2*x*m ≤ c + x^2*d) : m^2 ≤ c*d := by
  let x := m/d
  have eq : x*d = m := div_mul_cancel₀ _ dp.ne'
  have le := mul_le_mul_of_nonneg_right (test x) dp.le
  rw [show 2*x*m*d = 2*(x*d)*m by ring,add_mul,
    show x^2*d*d = (x*d)^2 by ring,eq] at le
  linarith only [le]

theorem time_square {g : ℝ → ℝ} (tb : t < b) (hi : IntervalIntegrable g volume t b)
    (hi2 : IntervalIntegrable (fun y => (g y)^2) volume t b) :
    (∫ y in t..b, g y)^2 ≤ (∫ y in t..b, (g y)^2)*(b-t) := by
  apply quadratic_test (sub_pos.mpr tb)
  intro x
  have cmp := intervalIntegral.integral_mono_on tb.le (hi.const_mul (2*x))
    (hi2.add (intervalIntegrable_const (c := x^2)))
    (fun y _ => by linarith only [sq_nonneg (g y - x)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi2 intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-t)] at cmp
  exact cmp

theorem rectangle_test (ha : RectRates F A U a t) (hg : RectRates F G U t b)
    (tb : t < b) (raw : ∀ p ∈ F, IntervalIntegrable (f p) volume a t)
    (factor : ∀ p ∈ F, ∀ x ∈ Icc a t, W x * A p x = f p x)
    (cost : IntervalIntegrable (fun x => W x ^ 2) volume a t)
    (bp : 0 < B) (cap : (∫ x in a..t, W x ^ 2) ≤ B) :
    (∑ p ∈ F, (∫ x in a..t, f p x) * (∫ y in t..b, G p y) / U p)^2 ≤
      rectMass F A G U a t b * ((b-t)*B) := by
  obtain ⟨i,eq⟩ := rectRaw_integral raw (fun _ hp => hg.integrable_rate hp) U
  rw [← eq]
  apply quadratic_test (mul_pos (sub_pos.mpr tb) bp)
  intro z
  have sq := rectOuter_integrable ha hg
  have fee := cost.const_mul (z^2*(b-t))
  have le := intervalIntegral.integral_mono_on ha.ordered (i.const_mul (2*z))
    (sq.add fee) (fun x hx => by
      have inside := intervalIntegral.integral_mono_on tb.le
        ((rectLinearInner_integrable hg f x).const_mul (2*z))
        ((rectInner_integrable hg A x).add (intervalIntegrable_const (c := (z*W x)^2)))
        (fun y _ => by
          have same : W x * rectSum F A G U x y = rectSum F f G U x y := by
            rw [rectSum,rectSum,Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [rectRow,rectRow,← mul_div_assoc,← mul_assoc,factor p hp x hx]
          rw [← same]
          linarith only [sq_nonneg (rectSum F A G U x y - z*W x)])
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (rectInner_integrable hg A x) intervalIntegrable_const,
        intervalIntegral.integral_const,smul_eq_mul] at inside
      exact inside.trans_eq (by ring))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add sq fee,
    intervalIntegral.integral_const_mul] at le
  exact le.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left cap
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr tb.le))).trans_eq (by ring)))

/-- Two finite Cauchy inequalities keep the cost ∑q²/v in the total.
No cutoff on the individual ratios q/v is needed. -/
theorem row_moment (F : Finset Lattice) (q v U : Lattice → ℝ)
    (qn : ∀ p ∈ F, 0 ≤ q p) (vp : ∀ p ∈ F, 0 < v p) (up : ∀ p ∈ F, 0 < U p) :
    (∑ p ∈ F, q p)^4 ≤ (∑ p ∈ F, v p * q p / U p)^2 *
      ((∑ p ∈ F, q p ^ 2 / v p) * ∑ p ∈ F, U p ^ 2 / v p) := by
  have first : (∑ p ∈ F, q p)^2 ≤
      (∑ p ∈ F, v p * q p / U p) * ∑ p ∈ F, q p * U p / v p := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
      (fun p hp => div_nonneg (mul_nonneg (vp p hp).le (qn p hp)) (up p hp).le)
      (fun p hp => div_nonneg (mul_nonneg (qn p hp) (up p hp).le) (vp p hp).le) ?_
    intro p hp
    exact le_of_eq (by have := vp p hp; have := up p hp; field_simp)
  have second : (∑ p ∈ F, q p * U p / v p)^2 ≤
      (∑ p ∈ F, q p ^ 2 / v p) * ∑ p ∈ F, U p ^ 2 / v p := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
      (fun p hp => div_nonneg (sq_nonneg _) (vp p hp).le)
      (fun p hp => div_nonneg (sq_nonneg _) (vp p hp).le) (fun _ _ => ?_)
    rw [div_pow,mul_pow,div_mul_div_comm,← sq]
  have sq := pow_le_pow_left₀ (sq_nonneg _) first 2
  rw [mul_pow,← pow_mul] at sq
  exact sq.trans (mul_le_mul_of_nonneg_left second (sq_nonneg _))

theorem rectMass_nonnegative (F : Finset Lattice) (A G : Lattice → ℝ → ℝ)
    (U : Lattice → ℝ) (ax : a ≤ t) (tb : t ≤ b) :
    0 ≤ rectMass F A G U a t b :=
  intervalIntegral.integral_nonneg ax fun _ _ =>
    intervalIntegral.integral_nonneg tb fun _ _ => sq_nonneg _

/-- One lower reading proportional to v, one proportional to q. -/
theorem rectangle_moment (ha : RectRates F A U a t) (hg : RectRates F G U t b)
    (tb : t < b) (raw : ∀ p ∈ F, IntervalIntegrable (f p) volume a t)
    (factor : ∀ p ∈ F, ∀ x ∈ Icc a t, W x * A p x = f p x)
    (cost : IntervalIntegrable (fun x => W x ^ 2) volume a t)
    (bp : 0 < B) (cap : (∫ x in a..t, W x ^ 2) ≤ B)
    (qn : ∀ p ∈ F, 0 ≤ q p) (vp : ∀ p ∈ F, 0 < v p) (up : ∀ p ∈ F, 0 < U p)
    {σ : ℝ} (sp : 0 < σ)
    (early : ∀ p ∈ F, σ*v p/5 ≤ ∫ x in a..t, f p x)
    (late : ∀ p ∈ F, σ*q p ≤ ∫ y in t..b, G p y) :
    (σ^2/5)^2 * (∑ p ∈ F, q p)^4 ≤ rectMass F A G U a t b * ((b-t)*B) *
      ((∑ p ∈ F, q p ^ 2 / v p) * ∑ p ∈ F, U p ^ 2 / v p) := by
  have both : σ^2/5 * (∑ p ∈ F, v p * q p / U p) ≤
      ∑ p ∈ F, (∫ x in a..t, f p x) * (∫ y in t..b, G p y) / U p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have e := early p hp
    have V := vp p hp
    have m := mul_le_mul e (late p hp) (mul_nonneg sp.le (qn p hp))
      (le_trans (by positivity) e)
    exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right m (up p hp).le)
  have nn : 0 ≤ ∑ p ∈ F, v p * q p / U p := Finset.sum_nonneg fun p hp =>
    div_nonneg (mul_nonneg (vp p hp).le (qn p hp)) (up p hp).le
  have cs := (pow_le_pow_left₀ (by positivity) both 2).trans
    (rectangle_test ha hg tb raw factor cost bp cap)
  rw [mul_pow] at cs
  refine (mul_le_mul_of_nonneg_left (row_moment F q v U qn vp up) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right cs (mul_nonneg
    (Finset.sum_nonneg fun p hp => div_nonneg (sq_nonneg _) (vp p hp).le)
    (Finset.sum_nonneg fun p hp => div_nonneg (sq_nonneg _) (vp p hp).le))

end
end APulso.CutFlow
