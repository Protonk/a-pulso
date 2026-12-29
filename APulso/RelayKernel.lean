import APulso.RelayHeat
import APulso.RelayRoots

/-! A row of the heat integral in (43) and (63). The measurable source
can switch infinitely often. The proof integrates a square against the
actual receiving kernel, including the case of a zero duration. -/

namespace APulso.RelayKernel
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

variable {s t l : ℝ} {d : ℝ → ℝ}

/-- The heat factor at the output, with the receiving date fixed. -/
def weight (l t r : ℝ) := Real.exp (l^2 * (r-t))

def paid (s t l : ℝ) (d : ℝ → ℝ) := ∫ r in s..t, weight l t r * d r

theorem continuous (l t : ℝ) : Continuous (weight l t) := by
  unfold weight
  fun_prop

theorem mass (st : s ≤ t) (l : ℝ) :
    (∫ r in s..t, weight l t r * l^2) ≤ 1 := by
  have rate (r : ℝ) (_ : r ∈ Ioo s t) :
      HasDerivAt (weight l t) (weight l t r * l^2) r := by
    unfold weight
    simpa using (((hasDerivAt_id' r).sub_const t).const_mul (l^2)).exp
  have h : IntervalIntegrable (fun r => weight l t r * l^2) volume s t :=
    ((continuous l t).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st
    (continuous l t).continuousOn rate h, show weight l t t = 1 by simp [weight]]
  exact sub_le_self _ (Real.exp_pos _).le

theorem integrable (st : s ≤ t) (hl : 0 < l)
    (meas : AEStronglyMeasurable d (volume.restrict (Icc s t)))
    (cost : IntervalIntegrable (fun r => d r ^ 2 / l) volume s t) :
    IntervalIntegrable d volume s t := by
  have b := cost.add (intervalIntegrable_const (c := l))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le st] at b ⊢
  refine Integrable.mono' b meas (Eventually.of_forall fun r => ?_)
  change ‖d r‖ ≤ d r ^ 2 / l + l
  rw [Real.norm_eq_abs, ← sub_le_iff_le_add, le_div_iff₀ hl]
  nlinarith only [sq_nonneg (|d r| - l), sq_abs (d r), mul_nonneg (abs_nonneg (d r)) hl.le]

theorem source_row (st : s ≤ t) (hl : 0 < l)
    (meas : AEStronglyMeasurable d (volume.restrict (Icc s t)))
    (cost : IntervalIntegrable (fun r => d r ^ 2 / l) volume s t) :
    l * paid s t l d ^ 2 ≤ ∫ r in s..t, d r ^ 2 / l := by
  let w := paid s t l d
  have i := (integrable st hl meas cost).continuousOn_mul (continuous l t).continuousOn
  have j : IntervalIntegrable (fun r => weight l t r * l^2) volume s t :=
    ((continuous l t).mul continuous_const).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on st (i.const_mul (2*l*w))
    ((j.const_mul (l*w^2)).add cost) (by
      intro r hr
      change 2*l*w * (weight l t r * d r) ≤ l*w^2 * (weight l t r * l^2) + d r ^ 2 / l
      have h1 : weight l t r ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hr.2))
      have h2 : 0 < weight l t r := Real.exp_pos _
      have sq := mul_nonneg h2.le (sq_nonneg (l^2*w - d r))
      rw [← sub_le_iff_le_add', le_div_iff₀ hl]
      linarith only [sq, mul_le_mul_of_nonneg_right h1 (sq_nonneg (d r))])
  rw [intervalIntegral.integral_add (j.const_mul _) cost, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  change 2*l*w*w ≤ l*w^2 * (∫ r in s..t, weight l t r * l^2) + _ at h
  change l*w^2 ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left (mass st l) (mul_nonneg hl.le (sq_nonneg w))]

/-- Integrability is deduced from the common source bound. It need not
be an extra regularity hypothesis on the changing masks. -/
theorem row_cost {D : ℝ → Lattice → ℝ} {a : ℝ → ℝ}
    (st : s ≤ t) (ia : IntervalIntegrable a volume s t)
    (meas : ∀ k, AEStronglyMeasurable (fun r => D r k) (volume.restrict (Icc s t)))
    (cost : ∀ r ∈ Icc s t, ∀ S : Finset Lattice,
      (∑ k ∈ S, D r k ^ 2 / length k) ≤ a r) (k : Lattice) :
    IntervalIntegrable (fun r => D r k ^ 2 / length k) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le st] at ia ⊢
  apply Integrable.mono_nonneg ia
  · simp only [div_eq_mul_inv]
    exact ((meas k).pow 2).mul aestronglyMeasurable_const
  · exact Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa using cost r hr {k}

/-- The selections in D can change with the date. A bound on each
finite set separately is enough if the right side is common to all. -/
theorem finite {D : ℝ → Lattice → ℝ} {a : ℝ → ℝ}
    (st : s ≤ t) (ia : IntervalIntegrable a volume s t)
    (meas : ∀ k, AEStronglyMeasurable (fun r => D r k) (volume.restrict (Icc s t)))
    (cost : ∀ r ∈ Icc s t, ∀ S : Finset Lattice,
      (∑ k ∈ S, D r k ^ 2 / length k) ≤ a r) (S : Finset Lattice) :
    (∑ k ∈ S, length k * paid s t (length k) (fun r => D r k) ^ 2) ≤ ∫ r in s..t, a r := by
  have ione := row_cost st ia meas cost
  let f (k : Lattice) (r : ℝ) := D r k ^ 2 / length k
  have it : IntervalIntegrable (fun r => ∑ k ∈ S, f k r) volume s t := by
    rw [show (fun r => ∑ k ∈ S, f k r) = ∑ k ∈ S, f k from
      funext fun r => (Finset.sum_apply r S f).symm]
    exact IntervalIntegrable.sum S (f := f) (fun k _ => ione k)
  have h := intervalIntegral.integral_mono_on st it ia (fun r hr => cost r hr S)
  rw [intervalIntegral.integral_finsetSum (s := S) (f := f) (fun k _ => ione k)] at h
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) h
  by_cases hk : k = 0
  · have z : length k = 0 := by rw [hk]; simp [length, vector]
    simp [f, z]
  exact source_row st (zero_lt_one.trans_le (frequency_gap hk)) (meas k) (ione k)

theorem full {D : ℝ → Lattice → ℝ} {a : ℝ → ℝ}
    (st : s ≤ t) (ia : IntervalIntegrable a volume s t)
    (meas : ∀ k, AEStronglyMeasurable (fun r => D r k) (volume.restrict (Icc s t)))
    (cost : ∀ r ∈ Icc s t, ∀ S : Finset Lattice,
      (∑ k ∈ S, D r k ^ 2 / length k) ≤ a r) :
    Summable (fun k => length k * paid s t (length k) (fun r => D r k) ^ 2) ∧
    (∑' k, length k * paid s t (length k) (fun r => D r k) ^ 2) ≤ ∫ r in s..t, a r := by
  have nn : 0 ≤ (fun k => length k * paid s t (length k) (fun r => D r k) ^ 2) :=
    fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  exact ⟨summable_of_sum_le nn (finite st ia meas cost),
    Real.tsum_le_of_sum_le nn (finite st ia meas cost)⟩

end
end APulso.RelayKernel
