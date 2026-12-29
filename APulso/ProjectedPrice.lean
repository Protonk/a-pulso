import APulso.ReverseOrders
import APulso.PairCarry

/-! Compare the projected sum of the two orders with its own heat
history. Hold the set of ordered pairs fixed during this comparison.
The geometric estimates used to choose the set are separate. -/

namespace APulso.ProjectedPrice
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open FourierProducts HeatCredit Set Finset MeasureTheory
open scoped InnerProductSpace
noncomputable section

abbrev Keys := Lattice × Lattice

def weight (x : Keys) :=
  128 * length x.1 ^ 3 * length x.2 ^ 3 / |length x.1 - length x.2|

def weighted (v : State) (x : Keys) := weight x * ‖combined v x.1 x.2‖

def total (u : ℝ → State) (S : Finset Keys) (t : ℝ) :=
  ∑ x ∈ S, weighted (u t) x

def start (a : State) (S : Finset Keys) := ∑ x ∈ S, weighted a x / decay x.1 x.2

def old (u : ℝ → State) (s : ℝ) (x : Keys) :=
  carried (decay x.1 x.2) s (fun r => weighted (u r) x)

def price (u : ℝ → State) (s c : ℝ) (S : Finset Keys) (t : ℝ) :=
  max (∑ x ∈ S, (weighted (u t) x - c * old u s x t)) 0

variable {u : ℝ → State} {f : ℝ → Coeffs} {s b c : ℝ}

theorem weighted_nn (v : State) (x : Keys) : 0 ≤ weighted v x := by
  have hp : 0 ≤ length x.1 := norm_nonneg _
  have hq : 0 ≤ length x.2 := norm_nonneg _
  unfold weighted weight
  positivity

/-- At this date compare the scalar products only on the smaller
set K. The projected sum may also use pairs outside K. -/
theorem dominates (v : State) (K S : Finset Keys) (sub : K ⊆ S)
    (keys : ∀ x ∈ K, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1+x.2 ≠ 0 ∧ length x.1 ≠ length x.2)
    (active : ∀ x ∈ K,
      ‖v.val x.1‖ / (8 * length x.1 * length x.2) ≤ ‖inner ℂ (freq x.2) (v.val x.1)‖ ∧
      ‖v.val x.2‖ / (8 * length x.2 * length x.1) ≤ ‖inner ℂ (freq x.1) (v.val x.2)‖) :
    ∑ x ∈ K, ‖v.val x.1‖ * ‖v.val x.2‖ ≤ ∑ x ∈ S, weighted v x := by
  refine le_trans (b := ∑ x ∈ K, weighted v x) (sum_le_sum fun x hx => ?_)
    (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => weighted_nn v x))
  obtain ⟨p,q,k,g⟩ := keys x hx
  obtain ⟨a,b⟩ := active x hx
  rw [weighted, weight, div_mul_eq_mul_div]
  apply (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr g))).mpr
  rw [mul_comm]
  exact product_bound v x.1 x.2 p q k a b

theorem weighted_cont (hu : Arc u f s b) (x : Keys) :
    ContinuousOn (fun t => weighted (u t) x) (Icc s b) :=
  continuousOn_const.mul ((incoming_cont hu (x.1+x.2) x.2).add
    (incoming_cont hu (x.1+x.2) x.1)).norm

private theorem old_cont (hu : Arc u f s b) (x : Keys) :
    ContinuousOn (old u s x) (Icc s b) :=
  carried_cont (decay_pos _ _) (weighted_cont hu x)

theorem price_le (hc : 0 ≤ c) (u : ℝ → State) (s : ℝ) (S : Finset Keys) (t : ℝ) :
    price u s c S t ≤ total u S t :=
  max_le (sum_le_sum fun x _ => sub_le_self _ (mul_nonneg hc
    (carried_nonneg (x := fun r => weighted (u r) x) (fun _ => weighted_nn _ _) _ _ _)))
    (sum_nonneg fun _ _ => weighted_nn _ _)

/-- The earlier value is the same weighted projected quantity. The
initial allowance and the time integral use the same set S. -/
theorem lower (hu : Arc u f s b) (sb : s ≤ b) (hc : 0 ≤ c) (S : Finset Keys) :
    (1 - c/2) * (∫ t in s..b, total u S t) ≤
      (∫ t in s..b, price u s c S t) + c/2 * start (u s) S := by
  have ci x := (weighted_cont hu x).intervalIntegrable_of_Icc (μ := volume) sb
  have oi x := (old_cont hu x).intervalIntegrable_of_Icc (μ := volume) sb
  let D (t : ℝ) := ∑ x ∈ S, (weighted (u t) x - c * old u s x t)
  have cd : ContinuousOn D (Icc s b) := continuousOn_finsetSum S fun x _ =>
    (weighted_cont hu x).sub (continuousOn_const.mul (old_cont hu x))
  have le : (∫ t in s..b, D t) ≤ ∫ t in s..b, price u s c S t :=
    intervalIntegral.integral_mono_on sb (cd.intervalIntegrable_of_Icc sb)
      ((cd.sup continuousOn_const).intervalIntegrable_of_Icc sb) (fun _ _ => le_max_left _ _)
  rw [← sub_le_iff_le_add]
  refine le_trans ?_ le
  unfold total start D
  rw [intervalIntegral.integral_finsetSum (fun x _ => ci x),
    intervalIntegral.integral_finsetSum (fun x _ => (ci x).sub ((oi x).const_mul c)),
    mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [intervalIntegral.integral_sub (ci x) ((oi x).const_mul c),
    intervalIntegral.integral_const_mul]
  have h := carried_bound (decay_pos x.1 x.2) sb (weighted_cont hu x) (fun _ => weighted_nn _ _)
  unfold old
  linarith only [mul_le_mul_of_nonneg_left h hc]

end
end APulso.ProjectedPrice
