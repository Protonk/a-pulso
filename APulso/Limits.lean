import APulso.Pulse

/-! At a fixed clock the terminal velocity controls the switch-off observable.
Recovering the discounted reading can also require the history's action. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Filter
open scoped Topology

variable {a b : State} {A : ℝ}

theorem observable_tendsto {ι : Type*} {l : Filter ι} {v : ι → State}
    (hv : Tendsto (fun i => minusOne ((v i).val - b.val)) l (𝓝 0)) :
    Tendsto (fun i => observable (v i)) l (𝓝 (observable b)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => 3 * minusOne ((v n).val - b.val))
    (fun _ => dist_nonneg) (fun n => ?_) ?_
  · rw [Real.dist_eq]
    exact observable_lipschitz (v n) b
  · simpa only [mul_zero] using hv.const_mul 3

variable {v : ℕ → State}

/-- Separate endpoint and action estimates suffice even at an endpoint
whose unforced lifetime is finite. -/
theorem History.tendsto_of_action (w : ∀ n, History a (v n))
    (hv : Tendsto (fun n => minusOne ((v n).val - b.val)) atTop (𝓝 0))
    (ha : Tendsto (fun n => (w n).action) atTop (𝓝 A)) :
    Tendsto (fun n => (w n).weight * observable (v n)) atTop (𝓝 (Real.exp (-A) * observable b)) :=
  ha.neg.rexp.mul (observable_tendsto hv)

/-- The budget carried to the limit is the limiting price actually paid.
Identifying it with a price computed from a limiting force is a separate step. -/
theorem History.limit_bound (w : ∀ n, History a (v n))
    (hv : Tendsto (fun n => minusOne ((v n).val - b.val)) atTop (𝓝 0))
    (ha : Tendsto (fun n => (w n).action) atTop (𝓝 A)) {C : ℝ}
    (hc : Tendsto (fun n => (w n).cost) atTop (𝓝 C)) :
    |Real.exp (-A) * observable b - observable a| ≤ C :=
  le_of_tendsto_of_tendsto' ((tendsto_of_action w hv ha).sub_const (observable a)).abs hc
    (fun n => (w n).bound)

/-- For an unforced global limiting state, the missing endpoint datum is
exactly the accumulated action. No convergence of the prices is required. -/
theorem History.tendsto_iff_action (w : ∀ n, History a (v n))
    (hv : Tendsto (fun n => minusOne ((v n).val - b.val)) atTop (𝓝 0))
    (hb : 0 < observable b) :
    Tendsto (fun n => (w n).weight * observable (v n)) atTop (𝓝 (Real.exp (-A) * observable b)) ↔
      Tendsto (fun n => (w n).action) atTop (𝓝 A) := by
  have hg := observable_tendsto hv
  constructor
  · intro hq
    have hp : Tendsto (fun n => (w n).weight) atTop (𝓝 (Real.exp (-A))) := by
      have h := hq.div hg hb.ne'
      rw [mul_div_cancel_right₀ _ hb.ne'] at h
      refine h.congr' ?_
      filter_upwards [hg.eventually (lt_mem_nhds hb)] with n hn
      exact mul_div_cancel_right₀ _ (ne_of_gt hn)
    simpa only [weight, Real.log_exp, neg_neg] using (hp.log (Real.exp_pos _).ne').neg
  · exact tendsto_of_action w hv

/-- When the limiting state has zero observable, the discount loses its
ability to distinguish actions. -/
theorem History.tendsto_of_zero (w : ∀ n, History a (v n))
    (hv : Tendsto (fun n => minusOne ((v n).val - b.val)) atTop (𝓝 0))
    (hb : observable b = 0) :
    Tendsto (fun n => (w n).weight * observable (v n)) atTop (𝓝 0) := by
  have hg := observable_tendsto hv
  rw [hb] at hg
  exact squeeze_zero (fun n => mul_nonneg (w n).weight_pos.le (G_nonneg _))
    (fun n => mul_le_of_le_one_left (G_nonneg _) (w n).weight_le_one) hg

end APulso
