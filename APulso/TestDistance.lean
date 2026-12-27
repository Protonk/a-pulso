import APulso.Payoff
import Toromi.LifetimeComparisonDensity

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev
noncomputable section

def deficit (c v : State) : ℝ := min 1 (3 * minusOne (v.val - c.val))

theorem stable_deficit (c : State) : StableTest (deficit c) := by
  have sm (u : State) : Summable (negativeRow u.val) :=
    (summable_masses u.property.1.1 (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).1
  have symm (x y : Coeffs) : minusOne (x - y) = minusOne (y - x) := by
    unfold minusOne
    apply tsum_congr
    intro k
    simp only [negativeRow, Pi.sub_apply, norm_sub_rev (x k) (y k)]
  have side (a b : State) : deficit c a - deficit c b ≤ 3 * minusOne (a.val - b.val) := by
    unfold deficit
    rcases le_total 1 (3 * minusOne (b.val - c.val)) with hb | hb
    · rw [min_eq_left hb]
      exact (sub_nonpos.mpr (min_le_left _ _)).trans (mul_nonneg (by norm_num) (minusOne_nonneg _))
    rw [min_eq_right hb]
    have step := (negative_sub_sum ((negative_sub_sum (sm a) (sm b)).1) ((negative_sub_sum (sm c) (sm b)).1)).2
    change minusOne (a.val - b.val - (c.val - b.val)) ≤
      minusOne (a.val - b.val) + minusOne (c.val - b.val) at step
    rw [sub_sub_sub_cancel_right] at step
    rw [symm c.val b.val] at step
    linarith [min_le_right (1 : ℝ) (3 * minusOne (a.val - c.val))]
  constructor
  · intro a
    exact ⟨le_min zero_le_one (mul_nonneg (by norm_num) (minusOne_nonneg _)), min_le_left _ _⟩
  intro a b
  apply abs_sub_le_iff.mpr
  refine ⟨side a b, ?_⟩
  simpa only [symm b.val a.val] using side b a

end
end APulso
