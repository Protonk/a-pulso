import APulso.HeatCredit
import Toromi.LifetimeComparisonProjection

/-! Pair the actual rows before comparing their values at different times.
Each ordered pair gets its own delay. No truncation of the equation is made. -/

namespace APulso.HeatCredit
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Toromi.PeriodicL2
open Set Finset Filter MeasureTheory
open scoped Topology
noncomputable section

variable {s b : ℝ} {u : ℝ → State} {f : ℝ → Coeffs}

/-- The maximum gives a positive rate also to the identically zero (0,0) product. -/
def decay (p q : Lattice) := max 1 (length p ^ 2 + length q ^ 2)

theorem decay_pos (p q : Lattice) : 0 < decay p q :=
  zero_lt_one.trans_le (le_max_left _ _)

def pair (u : ℝ → State) (p q : Lattice) (t : ℝ) := ‖(u t).val p‖ * ‖(u t).val q‖

def present (u : ℝ → State) (F : Finset Lattice) (t : ℝ) :=
  (∑ p ∈ F, ‖(u t).val p‖) ^ 2

def earlier (u : ℝ → State) (s : ℝ) (F : Finset Lattice) (t : ℝ) :=
  ∑ p ∈ F, ∑ q ∈ F, carried (decay p q) s (pair u p q) t

theorem present_eq (u : ℝ → State) (F : Finset Lattice) (t : ℝ) :
    present u F t = ∑ p ∈ F, ∑ q ∈ F, pair u p q t := by
  rw [present, sq, sum_mul_sum]
  rfl

theorem present_le (u : ℝ → State) (F : Finset Lattice) (t : ℝ) :
    present u F t ≤ wiener (u t).val ^ 2 := by
  have sm := summable_masses (u t).property.1.1
    (lower_order (u t).property.1.1 (by decide : 3 ≤ 5) (u t).property.2)
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
    (sm.2.1.sum_le_tsum F (fun _ _ => norm_nonneg _)) _

theorem earlier_nn (u : ℝ → State) (s : ℝ) (F : Finset Lattice) (t : ℝ) :
    0 ≤ earlier u s F t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => carried_nonneg
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ _ _

private theorem row_cont (hu : Arc u f s b) (p : Lattice) :
    ContinuousOn (fun t => ‖(u t).val p‖) (Icc s b) := by
  let get := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 p).comp unweight
  apply (get.continuous.comp_continuousOn hu.regular).norm.congr
  intro t _
  exact congrArg norm (unweight_modes (E := hilbert3 (u t))
    (u t).property.1.1 (fun _ => rfl) p).symm

theorem present_cont (hu : Arc u f s b) (F : Finset Lattice) :
    ContinuousOn (present u F) (Icc s b) :=
  (continuousOn_finsetSum _ (fun p _ => row_cont hu p)).pow 2

theorem earlier_cont (hu : Arc u f s b) (F : Finset Lattice) :
    ContinuousOn (earlier u s F) (Icc s b) :=
  continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun q _ =>
    carried_cont (decay_pos p q) ((row_cont hu p).fun_mul (row_cont hu q))

private theorem start_pair (u : ℝ → State) (p q : Lattice) (s : ℝ) :
    pair u p q s / decay p q ≤ negativeRow (u s).val p * negativeRow (u s).val q / 2 := by
  by_cases hp : p = 0
  · simp [pair, hp, negativeRow, (u s).property.1.1]
  by_cases hq : q = 0
  · simp [pair, hq, negativeRow, (u s).property.1.1]
  have pp := zero_lt_one.trans_le (frequency_gap hp)
  have pq := zero_lt_one.trans_le (frequency_gap hq)
  have bound : length p * length q * 2 ≤ decay p q := by
    apply le_trans _ (le_max_right _ _)
    linarith only [sq_nonneg (length p - length q)]
  have pos := decay_pos p q
  unfold negativeRow pair
  field_simp
  linarith only [mul_le_mul_of_nonneg_right bound
    (mul_nonneg (norm_nonneg ((u s).val p)) (norm_nonneg ((u s).val q)))]

private theorem sum_integral (sb : s ≤ b) (F : Finset Lattice) (y : Lattice → Lattice → ℝ → ℝ)
    (cy : ∀ p q, ContinuousOn (y p q) (Icc s b)) :
    (∫ t in s..b, ∑ p ∈ F, ∑ q ∈ F, y p q t) =
      ∑ p ∈ F, ∑ q ∈ F, ∫ t in s..b, y p q t := by
  rw [intervalIntegral.integral_finsetSum (f := fun p t => ∑ q ∈ F, y p q t)
    (fun p _ => (continuousOn_finsetSum F fun q _ => cy p q).intervalIntegrable_of_Icc sb)]
  exact sum_congr rfl fun p _ => intervalIntegral.integral_finsetSum
    (fun q _ => (cy p q).intervalIntegrable_of_Icc sb)

/-- The initial allowance is uniform in the set of rows. -/
theorem earlier_bound (hu : Arc u f s b) (sb : s ≤ b) (F : Finset Lattice) :
    (∫ t in s..b, earlier u s F t) ≤
      minusOne (u s).val ^ 2 / 4 + (∫ t in s..b, present u F t) / 2 := by
  have c (p q) : ContinuousOn (pair u p q) (Icc s b) :=
    (row_cont hu p).fun_mul (row_cont hu q)
  have h (p q) := carried_bound (decay_pos p q) sb (c p q)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have sm := (summable_masses (u s).property.1.1
    (lower_order (u s).property.1.1 (by decide : 3 ≤ 5) (u s).property.2)).1
  have start := pow_le_pow_left₀ (sum_nonneg fun p _ => negativeRow_nonneg (u s).val p)
    (sm.sum_le_tsum F (fun p _ => negativeRow_nonneg _ p)) 2
  simp_rw [present_eq]
  unfold earlier
  rw [sum_integral sb F _ (fun p q => carried_cont (decay_pos p q) (c p q)),
    sum_integral sb F _ c]
  refine le_trans (b := ∑ p ∈ F, ∑ q ∈ F,
    (negativeRow (u s).val p * negativeRow (u s).val q / 4 + (∫ t in s..b, pair u p q t) / 2))
    (sum_le_sum fun p _ => sum_le_sum fun q _ => ?_) ?_
  · linarith only [start_pair u p q s, h p q]
  simp only [sum_add_distrib, ← sum_div, ← sum_mul_sum]
  exact add_le_add_left (div_le_div_of_nonneg_right (by simpa only [sq, minusOne] using start)
    (by norm_num)) _

/-- The prefix is fixed before taking larger sets of rows. -/
theorem present_limit (hu : Arc u f s b) (sb : s ≤ b) :
    Tendsto (fun F : Finset Lattice => ∫ t in s..b, present u F t) atTop
      (𝓝 (∫ t in s..b, wiener (u t).val ^ 2)) := by
  have cw := (path_masses hu.regular (fun x _ => (u x).property.1.1)
    (fun _ _ _ => rfl)).2.1
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => wiener (u t).val ^ 2)
  · rw [uIoc_of_le sb]
    exact Eventually.of_forall fun F =>
      ((present_cont hu F).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Eventually.of_forall fun F => ae_of_all _ fun t _ => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ present u F t from sq_nonneg _)]
    exact present_le u F t
  · exact (cw.pow 2).intervalIntegrable_of_Icc sb
  · refine ae_of_all _ fun t _ => ?_
    have sm := (summable_masses (u t).property.1.1
      (lower_order (u t).property.1.1 (by decide : 3 ≤ 5) (u t).property.2)).2.1
    exact (show Tendsto (fun F : Finset Lattice => ∑ p ∈ F, ‖(u t).val p‖) atTop
      (𝓝 (wiener (u t).val)) from sm.hasSum).pow 2

end
end APulso.HeatCredit
