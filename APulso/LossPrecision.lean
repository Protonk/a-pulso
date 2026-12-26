import APulso.Shear

/-! Exact distinguishability has no uniform finite-precision analogue
on a ball in inverse-frequency mass. High-frequency shears lose no sign
in finite time, but their two endpoints and all discounted continuation
values can be arbitrarily close, uniformly from a prescribed time on. -/

namespace APulso.Shear
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Real Filter
open scoped Topology
noncomputable section

theorem wave_gap {N : ℕ} (hn : 0 < N) (x y : ℝ) :
    minusOne ((wave hn x).val - (wave hn y).val) = |x-y| := by
  rw [← wave_size hn (x-y), linear hn x, linear hn y, linear hn (x-y), sub_smul]

theorem opposite_gap {N : ℕ} (hn : 0 < N) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    minusOne ((PeriodicIVP.flow.value (wave hn x) t).val -
      (PeriodicIVP.flow.value (wave hn (-x)) t).val) =
      2 * x * exp (-((N:ℝ)^2 * t)) := by
  rw [wave_flow hn _ ht, wave_flow hn _ ht, wave_gap, neg_mul, mul_neg, sub_neg_eq_add,
    abs_of_pos (add_pos (mul_pos (exp_pos _) hx) (mul_pos (exp_pos _) hx))]
  ring

/-- Same action and fresh readings at every date. At any prescribed
positive delay the exact field gap persists but can be made arbitrarily
small alongside *all* the numerical discounted replies. The payoff
convention at failure does not include an extra bit for attainment. -/
theorem coast_fading {R T δ : ℝ} (hr : 0 < R) (ht : 0 < T) (hd : 0 < δ) :
    ∃ a b : State, minusOne a.val = R ∧ minusOne b.val = R ∧
      minusOne (a.val - b.val) = 2 * R ∧
      (∀ t : ℝ, 0 ≤ t → t ∈ (flowPrefix a).attained ∧ t ∈ (flowPrefix b).attained ∧
        flowAction a t = flowAction b t ∧
        observable (PeriodicIVP.flow.value a t) = observable (PeriodicIVP.flow.value b t)) ∧
      ∀ t ≥ T, let u := PeriodicIVP.flow.value a t
               let v := PeriodicIVP.flow.value b t
               0 < minusOne (u.val - v.val) ∧ minusOne (u.val - v.val) < δ ∧
               ∀ cs : List Instruction, |payoff cs u - payoff cs v| < δ := by
  have lim : Tendsto (fun n : ℕ => 3 * (2 * R * exp (-((n:ℝ)^2 * T)))) atTop (𝓝 0) := by
    have large : Tendsto (fun n : ℕ => (n:ℝ)^2 * T) atTop atTop :=
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const ht
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp large).const_mul (2*R)).const_mul 3
  obtain ⟨N,small,hn⟩ := ((lim.eventually_lt_const hd).and (eventually_gt_atTop 0)).exists
  refine ⟨wave hn R,wave hn (-R),by rw [wave_size,abs_of_pos hr],
    by rw [wave_size,abs_neg,abs_of_pos hr],?_,?_,?_⟩
  · rw [wave_gap,sub_neg_eq_add,abs_of_pos (add_pos hr hr),two_mul]
  · intro t h
    refine ⟨wave_live hn _ h,wave_live hn _ h,?_,?_⟩
    · rw [wave_action hn _ h,wave_action hn _ h,mul_neg,neg_sq,neg_sq]
    rw [wave_flow hn _ h,wave_flow hn _ h,wave_observable,wave_observable,mul_neg,neg_sq]
  · intro t h u v
    have gap : minusOne (u.val - v.val) = 2 * R * exp (-((N:ℝ)^2 * t)) :=
      opposite_gap hn hr (ht.le.trans h)
    have pos : 0 < minusOne (u.val - v.val) := by rw [gap]; positivity
    have tiny : 3 * minusOne (u.val - v.val) < δ := by
      rw [gap]
      apply lt_of_le_of_lt _ small
      gcongr
    exact ⟨pos,by linarith only [tiny,pos],fun cs => (payoff_lipschitz cs u v).trans_lt tiny⟩

end
end APulso.Shear
