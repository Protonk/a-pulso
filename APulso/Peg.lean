import APulso.CoastSign

/-! A sign test requiring only the elapsed time, one slow-mode
reading, and a lower bound on fresh G at the switch. -/

namespace APulso.SlowMode
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Toromi.FlowEnergy
open Toromi.Sobolev Toromi.PeriodicStability Set Filter Real
open scoped Topology
noncomputable section

variable {x : State} {B s t : ℝ}

theorem energy_density (v : State) : energy v ≤ wiener v.val ^ 2 := by
  have w := (summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.1
  have h : Summable (fun p => ‖v.val p‖^2) := by
    simpa [regular,profile] using lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  have e : energy v = ∑' p, ‖v.val p‖^2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  rw [e,wiener,sq,← tsum_mul_right]
  apply h.tsum_le_tsum _ (w.mul_right _)
  intro k
  rw [sq]
  exact mul_le_mul_of_nonneg_left (w.le_tsum _ (fun _ _ => norm_nonneg _)) (norm_nonneg _)

/-- Accumulated action bounds the remaining squared velocity. -/
theorem stock_price (live : t ∈ (flowPrefix x).attained) :
    (exp (2*t) - 1) * stock x t ≤ 2 * flowAction x t := by
  let f (s : ℝ) := exp (2*t-2*s) * stock x t
  have c : Continuous f := by unfold f; fun_prop
  have low (s : ℝ) (hs : s ∈ Icc 0 t) : f s ≤ flowDensity x s := by
    refine le_trans ?_ (energy_density _)
    unfold f
    rw [exp_sub,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _),mul_comm (energy _)]
    exact energy_decay live hs.1 hs.2
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) live.1 (c.intervalIntegrable 0 t)
    ((density_cont x live.1 live.2).intervalIntegrable_of_Icc live.1) low
  have law (s : ℝ) : HasDerivAt (fun s => -exp (2*t-2*s) * stock x t / 2) (f s) s := by
    apply (((((hasDerivAt_id' s).const_mul 2).const_sub (2*t)).exp.neg.mul_const
      (stock x t)).div_const 2).congr_deriv
    unfold f
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => law s)
    (c.intervalIntegrable 0 t),sub_self,exp_zero,mul_zero,sub_zero] at h
  unfold flowAction
  linarith only [h]

/-- Use the peg only at a positive elapsed time. -/
def peg (B t : ℝ) := 2*B / (exp (2*t) - 1)

theorem peg_bound (live : t ∈ (flowPrefix x).attained) (ht : 0 < t)
    (budget : flowAction x t ≤ B) : stock x t ≤ peg B t := by
  apply (le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < 2*t)))).mpr
  rw [mul_comm]
  exact (stock_price live).trans (mul_le_mul_of_nonneg_left budget (by norm_num))

theorem global_of_floor (floor : exp (-B) ≤ observable x) : Global x :=
  (exactWeight x).global_of_pos ((exp_pos _).trans_le floor)

theorem peg_of_floor (floor : exp (-B) ≤ observable x) (ht : 0 < t) : stock x t ≤ peg B t := by
  have live := global_of_floor floor _ ht.le
  have e : exp (-B) ≤ exp (-flowAction x t) := floor.trans (G_le_prefix _ live)
  exact peg_bound live ht (neg_le_neg_iff.mp (exp_le_exp.mp e))

theorem peg_limit (nn : 0 ≤ B) :
    Tendsto (fun t => exp t * peg B t) atTop (𝓝 0) := by
  have lim := tendsto_exp_neg_atTop_nhds_zero.const_mul (4*B)
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_nonneg (exp_pos _).le (div_nonneg (by positivity)
      (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have ge : 2 ≤ exp (2*t) := by linarith only [ht,add_one_le_exp (2*t)]
  rw [peg,← mul_div_assoc,exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (by linarith : 0 < exp (2*t)-1) (exp_pos _)]
  rw [mul_right_comm,← exp_add,← two_mul]
  nlinarith only [mul_le_mul_of_nonneg_left ge nn]

/-- Crossing once certifies the direction on the entire remaining
coast, including at times when the meter can no longer resolve it. -/
theorem lamp (q : SlowMode) (floor : exp (-B) ≤ observable x)
    (hs : 0 < s) {y η : ℝ} (err : |y - q.signal x s| ≤ η) (hit : peg B s + η < y) :
    0 < q.amplitude x ∧ ∀ t, s ≤ t → 0 < q.signal x t := by
  have live := global_of_floor floor
  have bound := peg_of_floor floor hs
  exact ⟨(q.positive_iff live).mpr ⟨s,hs.le,by linarith only [hit,bound,(abs_le.mp err).2]⟩,
    fun t st => q.noisy (live t (hs.le.trans st)) hs.le st bound err hit⟩

theorem peg_iff (q : SlowMode) (floor : exp (-B) ≤ observable x) (nn : 0 ≤ B) :
    0 < q.amplitude x ↔ ∃ s, 0 < s ∧ peg B s < q.signal x s := by
  constructor
  · intro pos
    have lim := (q.center_limit (global_of_floor floor)).sub (peg_limit nn)
    rw [sub_zero] at lim
    obtain ⟨s,hs,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (lim.eventually (lt_mem_nhds pos))).exists
    exact ⟨s,hs,lt_of_mul_lt_mul_left (sub_pos.mp h) (exp_pos s).le⟩
  rintro ⟨s,hs,hit⟩
  exact (q.positive_iff (global_of_floor floor)).mpr ⟨s,hs.le,(peg_of_floor floor hs).trans_lt hit⟩

end
end APulso.SlowMode
