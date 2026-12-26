import APulso.Track
import APulso.MeshHistory

/-! Tracking estimates yield endpoint limits as soon as their error
budgets tend to zero. Only eventual smallness is needed. -/

namespace APulso.Tracks
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Filter
open scoped Topology
variable {ι : Type*} {l : Filter ι} {a b : State} {p : ℝ}
  {cs : ι → List Instruction} {E : ι → ℝ}

/-- The undiscounted terminal readings converge even when the earliest
programs have no supplied realization. -/
theorem fresh_tendsto (hp : 0 < p) (tr : ∀ i, Tracks (cs i) a b p (E i))
    (e : Tendsto E l (𝓝 0)) :
    Tendsto (fun i => fresh (cs i) a) l (𝓝 (observable b)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun i => E i / p) (Eventually.of_forall fun _ => dist_nonneg)
    ?_ (by simpa using e.div_const p)
  filter_upwards [e.eventually_lt_const hp] with i small
  rw [Real.dist_eq, le_div_iff₀ hp, mul_comm]
  exact (tr i).fresh_error small

/-- For any supplied realizations, the terminal fields converge in
inverse-frequency mass and the accumulated actions converge to −log p. -/
theorem realized_tendsto (hp : 0 < p) (tr : ∀ i, Tracks (cs i) a b p (E i))
    (e : Tendsto E l (𝓝 0)) {y : ι → State} (w : ∀ i, History a (y i))
    (eq : ∀ i, (w i).events = cs i) :
    Tendsto (fun i => minusOne ((y i).val - b.val)) l (𝓝 0) ∧
    Tendsto (fun i => (w i).action) l (𝓝 (-Real.log p)) := by
  have bounds : ∀ᶠ i in l,
      |(w i).weight - p| + p * (3 * minusOne ((y i).val - b.val)) ≤ E i := by
    filter_upwards [e.eventually_lt_const hp] with i small
    obtain ⟨z, v, events, err⟩ := (tr i).exact_start small
    obtain ⟨state, action⟩ := v.events_inj (w i) (events.trans (eq i).symm)
    rw [History.weight, action, state] at err
    exact err
  constructor
  · refine squeeze_zero' (g := fun i => E i / (3*p))
      (Eventually.of_forall fun _ => minusOne_nonneg _) ?_ (by simpa using e.div_const (3*p))
    filter_upwards [bounds] with i bound
    rw [le_div_iff₀ (by positivity)]
    linarith only [bound, abs_nonneg ((w i).weight-p)]
  · have weights : Tendsto (fun i => (w i).weight) l (𝓝 p) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ e
      filter_upwards [bounds] with i bound
      rw [Real.dist_eq]
      exact (le_add_of_nonneg_right (mul_nonneg hp.le
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (minusOne_nonneg _)))).trans bound
    simpa only [History.weight, Real.log_exp, neg_neg] using (weights.log hp.ne').neg

end APulso.Tracks
