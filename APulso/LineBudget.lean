import APulso.LineHigh
import APulso.TerminalEnergy

/-! A single input may contribute to many dyadic cutoffs. Sum the
squared radii of all those cutoffs before charging the squared slope.
The resulting integral covers all attained times up to T. -/

namespace APulso.LineBudget
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl LineSupply Finset Set MeasureTheory Filter
noncomputable section

/-- For one input, sum only up to the last radius it can supply. -/
theorem geometric (I : Finset ℕ) (r : ℝ) :
    (∑ n ∈ I with (2:ℝ)^n ≤ 2*r, (2:ℝ)^(2*n)) ≤ 8*r^2 := by
  let J := I.filter (fun n => (2:ℝ)^n ≤ 2*r)
  change (∑ n ∈ J, (2:ℝ)^(2*n)) ≤ _
  rcases J.eq_empty_or_nonempty with empty | ne
  · rw [empty, sum_empty]
    positivity
  let m := J.max' ne
  have sub : J ⊆ range (m+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (J.le_max' n hn))
  have last : (2:ℝ)^m ≤ 2*r := (mem_filter.mp (J.max'_mem ne)).2
  have sq := pow_le_pow_left₀ (by positivity) last 2
  rw [← pow_mul, Nat.mul_comm, pow_mul] at sq
  have geo := geom_sum_mul ((2:ℝ)^2) (m+1)
  rw [pow_succ _ m] at geo
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  simp only [pow_mul]
  linarith only [geo, sq, sq_nonneg r]

/-- All the shells use the same squared slope at this date. -/
theorem pay (I : Finset ℕ) (v : State) :
    (∑ n ∈ I, (2:ℝ)^(2*n) * high n v) ≤ 8 * Brocot.slopeSize v := by
  have rows := hasSum_sum (s := I) (fun n _ => (high_sum n v).mul_left ((2:ℝ)^(2*n)))
  refine hasSum_le ?_ rows ((Brocot.squares v 1 (by decide)).mul_left 8)
  intro q
  simpa only [sum_filter, sum_mul, ite_mul, mul_ite, mul_zero, zero_mul, profile,
    pow_one, mul_pow, mul_assoc] using
    mul_le_mul_of_nonneg_right (geometric I (length q)) (sq_nonneg ‖v.val q‖)

variable {u g : ℝ → State} {s T : ℝ}

/-- Continuity is only needed at dates strictly between s and T. -/
theorem integrable (h : TerminalRows.Run u g s T) (n : ℕ) :
    IntervalIntegrable (fun r => high n (u r)) volume s T := by
  have c : ContinuousOn (fun r => high n (u r)) (Ioo s T) := by
    intro r hr
    obtain ⟨t,rt,ht⟩ := exists_between hr.2
    have ct := high_cont (h.arc t ⟨(hr.1.trans rt).le,ht⟩) n
    exact (ct.continuousAt (Icc_mem_nhds hr.1 rt)).continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.lt.le]
  have bound := (intervalIntegrable_iff_integrableOn_Ioo_of_le h.lt.le).mp
    (h.slope_integrable.const_mul 8)
  refine Integrable.mono' bound (c.aestronglyMeasurable measurableSet_Ioo)
    (Eventually.of_forall fun r => ?_)
  have single := pay {n} (u r)
  rw [sum_singleton] at single
  rw [Real.norm_of_nonneg (high_nn _ _)]
  exact (le_mul_of_one_le_left (high_nn _ _) (one_le_pow₀ one_le_two)).trans single

theorem bound (h : TerminalRows.Run u g s T) (I : Finset ℕ) :
    (∑ n ∈ I, (2:ℝ)^(2*n) * ∫ r in s..T, high n (u r)) ≤
      8 * ∫ r in s..T, Brocot.slopeSize (u r) := by
  let f (n : ℕ) (r : ℝ) := (2:ℝ)^(2*n) * high n (u r)
  have each (n : ℕ) (_ : n ∈ I) : IntervalIntegrable (f n) volume s T :=
    (integrable h n).const_mul _
  have all : IntervalIntegrable (fun r => ∑ n ∈ I, f n r) volume s T := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum I each
  have le := intervalIntegral.integral_mono_on h.lt.le all (h.slope_integrable.const_mul 8)
    (fun r _ => pay I (u r))
  rw [intervalIntegral.integral_finsetSum each] at le
  simpa only [f, intervalIntegral.integral_const_mul] using le

theorem summable (h : TerminalRows.Run u g s T) :
    Summable (fun n : ℕ => (2:ℝ)^(2*n) * ∫ r in s..T, high n (u r)) :=
  summable_of_sum_le (fun n => mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg h.lt.le (fun _ _ => high_nn _ _))) (bound h)

theorem total (h : TerminalRows.Run u g s T) :
    (∑' n : ℕ, (2:ℝ)^(2*n) * ∫ r in s..T, high n (u r)) ≤
      8 * ∫ r in s..T, Brocot.slopeSize (u r) :=
  le_of_tendsto (summable h).hasSum (Eventually.of_forall (bound h))

end
end APulso.LineBudget
