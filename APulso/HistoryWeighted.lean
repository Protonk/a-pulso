import APulso.HistoryBand

/-! Charge the allowance at one derivative below the cutoff and at
half a derivative above it. Interchanging an input and the output
keeps the same weighted estimate for all three keys. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot Finset Filter Real
noncomputable section

/-- Squared cost of the allowance at cutoff P. -/
def weightedSlope (P : ℝ) (B : Lattice → ℝ) :=
  ∑' i, (length i * B i)^2 / max P (length i)

variable {P A H W : ℝ} {B Z : Lattice → ℝ}

theorem weightedSlope_nn (P : ℝ) (B : Lattice → ℝ) : 0 ≤ weightedSlope P B :=
  tsum_nonneg fun _ => div_nonneg (sq_nonneg _) ((norm_nonneg _).trans (le_max_right ..))

theorem Allowance.weightedSlope_sum (hb : Allowance B) (pp : 0 < P) :
    HasSum (fun i => (length i * B i)^2 / max P (length i)) (weightedSlope P B) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun _ => div_nonneg (sq_nonneg _)
    (pp.le.trans (le_max_left ..)))
    (fun _ => div_le_div_of_nonneg_left (sq_nonneg _) pp (le_max_left ..))
    (hb.slope.div_const P)

theorem Allowance.weightedSlope_le (hb : Allowance B) (pp : 0 < P) :
    weightedSlope P B ≤ (∑' i, (length i * B i)^2) / P :=
  hasSum_le (fun _ => div_le_div_of_nonneg_left (sq_nonneg _) pp (le_max_left ..))
    (hb.weightedSlope_sum pp) (hb.slope.hasSum.div_const P)

private def reduced (P : ℝ) (B : Lattice → ℝ) (p : Lattice) :=
  B p / √(max P (length p))

private theorem recover (pp : 0 < P) (B : Lattice → ℝ) (p : Lattice) :
    √(max P (length p)) * reduced P B p = B p :=
  mul_div_cancel₀ _ (sqrt_pos.mpr (pp.trans_le (le_max_left ..))).ne'

private theorem reduced_sum (hb : Allowance B) (pp : 0 < P) :
    HasSum (fun p => (length p * reduced P B p)^2) (weightedSlope P B) := by
  refine (hb.weightedSlope_sum pp).congr_fun ?_
  intro p
  rw [reduced,← mul_div_assoc,div_pow,sq_sqrt (pp.le.trans (le_max_left ..))]

/-- Test the convolution with the weighted amplitude of a third row. -/
private theorem pair_cost (v : State) (bz : B 0 = 0)
    (bh : HasSum (fun i => (length i * B i)^2) H)
    (zw : HasSum (fun i => (length i * Z i)^2) W) (F : Finset Lattice) :
    (∑ i ∈ F, length i * Z i * (√(length i) * mixCost B v i)) ≤
      √(312 * (W * H) * slopeSize v) := by
  have cap := (zw.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq zw.tsum_eq
  have wn : 0 ≤ W := (sum_nonneg fun _ _ => sq_nonneg _).trans cap
  have conv := SupplyConvolution.bound bz (by simp [v.property.1.1]) bh (amplitude_slope v)
  have bound : (∑ i ∈ F, (√(length i) * mixCost B v i)^2) ≤ 312 * (H * slopeSize v) := by
    refine le_trans (le_of_eq ?_) ((conv.1.sum_le_tsum F
      (fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _))).trans conv.2)
    apply sum_congr rfl
    intro i _
    change _ = (length i * mixCost B v i)^2 / length i
    rw [mul_pow,sq_sqrt (show 0 ≤ length i from norm_nonneg _)]
    by_cases zero : length i = 0
    · simp [zero]
    field_simp
  apply Real.le_sqrt_of_sq_le
  refine (sum_mul_sq_le_sq_mul_sq F (fun i => length i * Z i)
    (fun i => √(length i) * mixCost B v i)).trans ?_
  exact (mul_le_mul cap bound (sum_nonneg fun _ _ => sq_nonneg _) wn).trans_eq (by ring)

private def part (v : State) (Z B : Lattice → ℝ) (i p : Lattice) :=
  length i * Z i * (√(length i) * (B p * ‖v.val (i-p)‖))

private theorem partial_cost (v : State) (bz : B 0 = 0) (bn : ∀ p, 0 ≤ B p) (zn : ∀ p, 0 ≤ Z p)
    (bh : HasSum (fun i => (length i * B i)^2) H)
    (zw : HasSum (fun i => (length i * Z i)^2) W) (F G : Finset Lattice) :
    (∑ i ∈ F, ∑ p ∈ G, part v Z B i p) ≤ √(312 * (W * H) * slopeSize v) := by
  refine le_trans (sum_le_sum ?_) (pair_cost v bz bh zw F)
  intro i _
  have sm := SupplyConvolution.converges bz (by simp [v.property.1.1]) bh.summable
    (amplitude_slope v).summable i
  simp only [part,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sm.sum_le_tsum G fun p _ => mul_nonneg (bn p) (norm_nonneg _)) (sqrt_nonneg _))
    (mul_nonneg (norm_nonneg _) (zn i))

private theorem part_nn (v : State) (zn : ∀ i, 0 ≤ Z i) (bn : ∀ i, 0 ≤ B i) (i p : Lattice) :
    0 ≤ part v Z B i p :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (zn _))
    (mul_nonneg (sqrt_nonneg _) (mul_nonneg (bn _) (norm_nonneg _)))

/-- If the input is longer than the output, use that input as the
new output. Reflection of the remaining key preserves its norm. -/
private theorem part_le (v : State) (hb : Allowance B) (pp : 0 < P) {i : Lattice}
    (hi : P ≤ length i) (p : Lattice) :
    length i * ‖v.val i‖ * (B p * ‖v.val (i-p)‖) ≤
      part v (fun q => ‖v.val q‖) (reduced P B) i p +
      part v (reduced P B) (fun q => ‖v.val q‖) p i := by
  have nn (q) : 0 ≤ reduced P B q := div_nonneg (hb.nn q) (sqrt_nonneg _)
  have xn (q) := norm_nonneg (v.val q)
  rcases le_total (length p) (length i) with small|large
  · refine le_add_of_le_of_nonneg ?_ (part_nn v nn xn p i)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (xn i))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (max_le hi small)) (mul_nonneg (nn p) (xn (i-p))))
    rw [← mul_assoc,recover pp]
  · refine le_add_of_nonneg_of_le (part_nn v xn nn i p) ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right large (xn i))
      (mul_nonneg (hb.nn p) (xn (i-p)))).trans_eq ?_
    have eq := recover pp B p
    rw [max_eq_right (hi.trans large)] at eq
    have rev : ‖v.val (p-i)‖ = ‖v.val (i-p)‖ := by
      rw [← neg_sub i p,mirror_norm v.property.1]
    rw [part,rev,← eq]
    ring

private theorem weighted_root (v : State) (P : ℝ) (B : Lattice → ℝ) :
    √(312 * (weightedSlope P B * slopeSize v) * slopeSize v) =
      √312 * √(weightedSlope P B) * slopeSize v := by
  have yn : 0 ≤ slopeSize v := sq_nonneg _
  have wn := weightedSlope_nn P B
  rw [show 312 * (weightedSlope P B * slopeSize v) * slopeSize v =
    312 * weightedSlope P B * slopeSize v ^ 2 by ring, sqrt_mul (by positivity),
    sqrt_sq yn, sqrt_mul (by norm_num : (0:ℝ) ≤ 312)]

/-- The two appearances of the half-derivative convolution bound
pay for both orderings of the longer key. -/
theorem weighted_input_le (v : State) (hb : Allowance B) (pp : 0 < P)
    (F : Finset Lattice) (high : ∀ i ∈ F, P ≤ length i) :
    (∑ i ∈ F, length i * ‖v.val i‖ * mixCost B v i) ≤
      2 * √312 * √(weightedSlope P B) * slopeSize v := by
  have xn (q) := norm_nonneg (v.val q)
  have nn (q) : 0 ≤ reduced P B q := div_nonneg (hb.nn q) (sqrt_nonneg _)
  have xz : ‖v.val 0‖ = 0 := by simp [v.property.1.1]
  have rz : reduced P B 0 = 0 := by simp [reduced,hb.zero]
  have conv (i) (_ : i ∈ F) : Tendsto (fun G : Finset Lattice =>
      ∑ p ∈ G, length i * ‖v.val i‖ * (B p * ‖v.val (i-p)‖)) atTop
      (nhds (length i * ‖v.val i‖ * mixCost B v i)) :=
    (SupplyConvolution.converges hb.zero xz hb.slope
      (amplitude_slope v).summable i).hasSum.mul_left _
  apply le_of_tendsto (tendsto_finsetSum F conv)
  refine Eventually.of_forall fun G => ?_
  have one := partial_cost v rz nn xn (reduced_sum hb pp) (amplitude_slope v) F G
  have two := partial_cost v xz xn nn (amplitude_slope v) (reduced_sum hb pp) G F
  rw [mul_comm (slopeSize v) (weightedSlope P B),weighted_root] at one
  rw [weighted_root,sum_comm] at two
  refine le_trans ?_ ((add_le_add one two).trans_eq (by ring))
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i hi => sum_le_sum fun p _ => part_le v hb pp (high i hi) p

theorem weighted_output_le (v : State) (hb : Allowance B) (pp : 0 < P)
    (F : Finset Lattice) (high : ∀ i ∈ F, P ≤ length i) :
    (∑ i ∈ F, length i * B i * mixCost (fun q => ‖v.val q‖) v i) ≤
      √312 * √(weightedSlope P B) * slopeSize v := by
  rw [← weighted_root]
  refine le_trans (le_of_eq ?_) (pair_cost v (by simp [v.property.1.1])
    (amplitude_slope v) (reduced_sum hb pp) F)
  refine sum_congr rfl fun i hi => ?_
  have eq := recover pp B i
  rw [max_eq_right (high i hi)] at eq
  rw [← eq]
  ring

/-- The weight follows the allowance in both input and output terms.
The further list of erasures pays the full inverse cutoff. -/
theorem historyCost_weighted_le (v : State) (hb : Allowance B) (ha : 1 ≤ A) (k : ℕ)
    (pp : 0 < P) (F : Finset Lattice) (high : ∀ i ∈ F, P ≤ length i) :
    (∑ i ∈ F, historyCost B A k v i) ≤
      10 * √312 * A * √(weightedSlope P B) * slopeSize v +
      2 * √(k * energy v) * slopeSize v / P := by
  have an := zero_le_one.trans ha
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (weighted_input_le v hb pp F high) (show 0 ≤ 4*A by positivity))
    (mul_le_mul_of_nonneg_left (list_pair v k pp F high) zero_le_two))
    (mul_le_mul_of_nonneg_left (weighted_output_le v hb pp F high)
      (show 0 ≤ 2*A by positivity))).trans_eq ?_)
  · simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold historyCost inputCost
    ring
  · ring

/-- The bound holds for all outputs above the cutoff at once. -/
theorem historyCost_weighted_tsum (v : State) (hb : Allowance B) (ha : 1 ≤ A) (k : ℕ)
    (pp : 0 < P) :
    Summable (fun i => if P ≤ length i then historyCost B A k v i else 0) ∧
      (∑' i, if P ≤ length i then historyCost B A k v i else 0) ≤
      10 * √312 * A * √(weightedSlope P B) * slopeSize v +
      2 * √(k * energy v) * slopeSize v / P := by
  have nn (i : Lattice) : 0 ≤ if P ≤ length i then historyCost B A k v i else 0 :=
    ite_nonneg (historyCost_nn hb ha k v i) le_rfl
  have cap (F : Finset Lattice) := historyCost_weighted_le v hb ha k pp
    (F.filter fun i => P ≤ length i) (fun _ hi => (mem_filter.mp hi).2)
  simp only [sum_filter] at cap
  exact ⟨summable_of_sum_le nn cap, Real.tsum_le_of_sum_le nn cap⟩

end
end APulso.CutFlow
