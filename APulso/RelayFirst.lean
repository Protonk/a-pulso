import APulso.RelayCost
import APulso.RelayOutside
import APulso.RelayOmitted

/-! At depth one every occupied input already belongs to the previous
depth. The convolution in (54) vanishes. Apply the heat estimate to the
remaining source on an arbitrary attained prefix. -/

namespace APulso.RelayFirst
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime SupplyBound RelayMarks RelayOmitted
open RelayLate RelayRoots RelayKernel SupplyConvolution
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section

variable {a : State} {g u : ℝ → State} {b H t θ η M : ℝ}

private theorem missing_zero (u : ℝ → State) (b θ η M r : ℝ) (k : Lattice) :
    missing (u r) (marked u b θ η M 0 r) k = 0 := by
  unfold missing
  split
  · rfl
  · exact le_antisymm (le_of_not_gt (fun p => ‹k ∉ marked u b θ η M 0 r› p)) (norm_nonneg _)

/-- Take the final active step. The first factor of K is zero for
every key and every date, even when that key is unoccupied. -/
theorem below_free (arc : Arc u (fun r => (g r).val) b t)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b t))
    (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η) {r : ℝ} (hr : r ∈ Icc b t) (k : Lattice) :
    missing (u r) (marked u b θ η M 1 r) k ≤ free u g b θ M r k := by
  let j := Nat.log 8 ⌊length k⌋₊
  have active : j < RelayRank.cap (length k) := Nat.lt_succ_self _
  have le := step arc cg hr hθ hM hη 0 active
  rw [stop u b θ η M 0 r k (show RelayRank.cap (length k) ≤ j+1 from le_rfl)] at le
  simpa only [K, missing_zero, zero_mul, tsum_zero, mul_zero, paid,
    intervalIntegral.integral_zero, add_zero] using le

def heat (b l x : ℝ) (D : ℝ → ℝ) (r : ℝ) :=
  RelayKernel.weight l r b * x + paid b r l D

/-- Integrating factor for a merely interval-integrable source. -/
theorem heat_law {D : ℝ → ℝ} (bt : b ≤ t) (iD : IntervalIntegrable D volume b t)
    (l x : ℝ) :
    AbsolutelyContinuousOnInterval (heat b l x D) b t ∧
    ∀ᵐ r ∂volume.restrict (Icc b t), deriv (heat b l x D) r = D r - l^2 * heat b l x D r := by
  let W r := Real.exp (-(l^2)*r)
  let A r := Real.exp (l^2*b)*x + ∫ v in b..r, Real.exp (l^2*v)*D v
  have eq : heat b l x D = fun r => W r * A r := by
    funext r
    unfold W A heat paid RelayKernel.weight
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    · rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have cw' : Continuous (fun v : ℝ => Real.exp (l^2*v)) := by fun_prop
  have i := iD.continuousOn_mul cw'.continuousOn
  have start : b ∈ uIcc b t := by simp
  have cw : AbsolutelyContinuousOnInterval W b t := by
    have c : ContDiff ℝ 1 W := by unfold W; fun_prop
    exact c.contDiffOn.absolutelyContinuousOnInterval
  have ca : AbsolutelyContinuousOnInterval A b t :=
    contDiffOn_const.absolutelyContinuousOnInterval.fun_add
      (i.absolutelyContinuousOnInterval_intervalIntegral start)
  rw [eq]
  refine ⟨cw.fun_mul ca, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae i.ae_hasDerivAt_integral]
    with r hr h
  have mem : r ∈ uIcc b t := by rwa [uIcc_of_le bt]
  have da : HasDerivAt A (Real.exp (l^2*r)*D r) r := (h mem b start).const_add _
  have dw : HasDerivAt W (W r * -(l^2)) r := by
    simpa [W] using ((hasDerivAt_id' r).const_mul (-(l^2))).exp
  rw [(dw.fun_mul da).deriv, ← mul_assoc (W r) (Real.exp _)]
  rw [show W r * Real.exp (l^2*r) = 1 by
    rw [show W r = Real.exp (-(l^2)*r) from rfl, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero]]
  ring

/-- The half-derivative estimate at one output. The zero key has zero
weight in both energy sums. -/
theorem heat_row {D : ℝ → ℝ} {l : ℝ} (bt : b ≤ t) (hl : 0 ≤ l)
    (iD : IntervalIntegrable D volume b t)
    (iD2 : IntervalIntegrable (fun r => D r ^ 2 / l) volume b t) (x : ℝ) :
    l * heat b l x D t ^ 2 + (∫ r in b..t, l^3 * heat b l x D r ^ 2) ≤
      l * x ^ 2 + ∫ r in b..t, D r ^ 2 / l := by
  rcases hl.eq_or_lt with zero | pos
  · simp [← zero]
  have law := heat_law bt iD l x
  have sq (r : ℝ) : (D r / l) ^ 2 = (D r ^ 2 / l) / l := by ring
  have i : IntervalIntegrable (fun r => (D r / l) ^ 2) volume b t := by
    simp_rw [sq]
    exact iD2.div_const _
  have h := RelayHeat.row (l := l) (f := fun r => D r / l) bt law.1 i (by
    simpa only [mul_div_cancel₀ _ pos.ne'] using law.2)
  have scaled := mul_le_mul_of_nonneg_left h hl
  have initial : heat b l x D b = x := by simp [heat, paid, RelayKernel.weight]
  rw [initial, mul_add, mul_add, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul] at scaled
  simpa only [← mul_assoc, ← pow_succ', sq, mul_div_cancel₀ _ pos.ne'] using scaled

/-- Any finite family of heat rows can use a common bound on the whole
source. The time variable of the source is its first argument. -/
theorem heat_finite {D : ℝ → Lattice → ℝ} {B : ℝ → ℝ} (bt : b ≤ t)
    (iD : ∀ k, IntervalIntegrable (fun r => D r k) volume b t)
    (iB : IntervalIntegrable B volume b t)
    (cost : ∀ r ∈ Icc b t, ∀ S : Finset Lattice, ∑ k ∈ S, D r k ^ 2 / length k ≤ B r)
    (x : Lattice → ℝ) (S : Finset Lattice) :
    let w k := heat b (length k) (x k) (fun r => D r k)
    (∑ k ∈ S, length k * w k t ^ 2) + (∫ r in b..t, ∑ k ∈ S, length k ^ 3 * w k r ^ 2) ≤
      (∑ k ∈ S, length k * x k ^ 2) + ∫ r in b..t, B r := by
  intro w
  have m k := ((intervalIntegrable_iff_integrableOn_Icc_of_le bt).mp
    (iD k)).aestronglyMeasurable
  have i2 := row_cost bt iB m cost
  have i3 (k) (_ : k ∈ S) :
      IntervalIntegrable (fun r => length k ^ 3 * w k r ^ 2) volume b t :=
    (((heat_law bt (iD k) (length k) (x k)).1.continuousOn.pow 2).intervalIntegrable
      (μ := volume)).const_mul _
  have ic : IntervalIntegrable (fun r => ∑ k ∈ S, D r k ^ 2 / length k) volume b t := by
    let f k r := D r k ^ 2 / length k
    rw [show (fun r => ∑ k ∈ S, D r k ^ 2 / length k) = ∑ k ∈ S, f k from
      funext fun r => (Finset.sum_apply r S f).symm]
    exact IntervalIntegrable.sum S (f := f) (fun k _ => i2 k)
  refine le_trans ?_ (add_le_add le_rfl
    (intervalIntegral.integral_mono_on bt ic iB (fun r hr => cost r hr S)))
  rw [intervalIntegral.integral_finsetSum i3,
    intervalIntegral.integral_finsetSum (s := S) (f := fun k r => D r k ^ 2 / length k)
      (fun k _ => i2 k), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => heat_row bt (norm_nonneg _) (iD k) (i2 k) _

def source (u g : ℝ → State) (M r : ℝ) (k : Lattice) :=
  ‖(g r).val k‖ + cheap u M k r

def cost (u g : ℝ → State) (M r : ℝ) :=
  2 * (energy (g r) + RelayMotion.rate u (fun _ => M ^ 2) r)

theorem source_bound (u g : ℝ → State) (hM : 0 ≤ M) (r : ℝ) (S : Finset Lattice) :
    ∑ k ∈ S, source u g M r k ^ 2 / length k ≤ cost u g M r := by
  have d := cheap_bound (u r) (fun k => cheap u M k r) (M := M) (by
    intro k _
    exact (abs_of_nonneg (mul_nonneg hM (Real.sqrt_nonneg _))).le)
  have e : HasSum (fun k => ‖(g r).val k‖ ^ 2) (energy (g r)) := by
    simpa [profile, Brocot.energy_eq] using Brocot.squares (g r) 0 (by decide)
  have ed := (e.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq e.tsum_eq
  have dd := ((d.1.sum_le_tsum S (fun _ _ => div_nonneg (sq_nonneg _)
    (norm_nonneg _))).trans d.2).trans_eq (mul_assoc (M ^ 2) _ _).symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add ed dd) zero_le_two)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = 0
  · have zero : length k = 0 := by rw [hk]; simp [length, vector]
    rw [zero, div_zero]
    exact mul_nonneg zero_le_two
      (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (norm_nonneg _)))
  have pos := zero_lt_one.trans_le (frequency_gap hk)
  calc
    _ ≤ 2 * (‖(g r).val k‖ ^ 2 / length k + cheap u M k r ^ 2 / length k) := by
      rw [← add_div, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ pos.le
      unfold source
      nlinarith only [sq_nonneg (‖(g r).val k‖ - cheap u M k r)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (div_le_self (sq_nonneg _) (frequency_gap hk)) le_rfl) zero_le_two

theorem source_cost (a : State) (M : ℝ)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b H)) :
    ∃ C : ℝ, ∀ t u, Prefix a g b H t u →
      IntervalIntegrable (cost u g M) volume b t ∧ (∫ r in b..t, cost u g M r) ≤ C := by
  have budget := RelayLate.constant a cg (sq_nonneg M)
  obtain ⟨C,limit⟩ := budget.bounded
  refine ⟨2 * ((∫ r in b..H, energy (g r)) + C), fun t u p => ?_⟩
  have e := RelayCost.energy_cont cg
  have i := (e.mono (Icc_subset_Icc_right p.date.2)).intervalIntegrable_of_Icc
    p.date.1 (μ := volume)
  have j := budget.integrable _ _ p
  refine ⟨(i.add j).const_mul _, ?_⟩
  unfold cost
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i j]
  exact mul_le_mul_of_nonneg_left (add_le_add (intervalIntegral.integral_mono_interval
    le_rfl p.date.1 p.date.2 (Eventually.of_forall fun _ => energy_nn _)
    (e.intervalIntegrable_of_Icc (p.date.1.trans p.date.2))) (limit t u p)) zero_le_two

private def part (n : ℕ) (S : Finset Lattice) (x : State) (P : Set Lattice) :=
  ∑ k ∈ S, length k ^ n * missing x P k ^ 2

private theorem part_nn (n : ℕ) (S : Finset Lattice) (x : State) (P : Set Lattice) :
    0 ≤ part n S x P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)

private theorem part_le (S : Finset Lattice) (x : State) (P : Set Lattice) :
    part 3 S x P ≤ Zout x P :=
  ((Zout_sum x P).summable.sum_le_tsum S
    (fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))).trans_eq
      (Zout_sum x P).tsum_eq

private theorem part_integrable {f : ℝ → Coeffs} (arc : Arc u f b t) (bt : b ≤ t)
    (hM : 0 ≤ M) (θ η : ℝ) (d : ℕ) (S : Finset Lattice) :
    IntervalIntegrable (fun r => part 3 S (u r) (marked u b θ η M d r)) volume b t := by
  have iz := RelayCost.Zout_integrable arc bt hM θ η d
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le bt] at iz ⊢
  refine Integrable.mono_nonneg iz ?_ (Eventually.of_forall fun _ => part_nn ..)
    (Eventually.of_forall fun _ => part_le ..)
  apply AEMeasurable.aestronglyMeasurable
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
  apply Finset.measurable_fun_sum
  intro k _
  exact measurable_const.mul ((missing_measurable arc (marked_open arc hM θ η d) k).pow_const 2)

private theorem part_limit {f : ℝ → Coeffs} (arc : Arc u f b t) (bt : b ≤ t)
    (hM : 0 ≤ M) (θ η : ℝ) (d : ℕ) :
    Tendsto (fun S => ∫ r in b..t, part 3 S (u r) (marked u b θ η M d r)) atTop
      (𝓝 (∫ r in b..t, Zout (u r) (marked u b θ η M d r))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun r => Zout (u r) (marked u b θ η M d r))
  · rw [uIoc_of_le bt]
    exact Eventually.of_forall fun S =>
      (part_integrable arc bt hM θ η d S).aestronglyMeasurable
  · refine Eventually.of_forall fun S => ae_of_all _ fun r _ => ?_
    rw [Real.norm_of_nonneg (part_nn ..)]
    exact part_le ..
  · exact RelayCost.Zout_integrable arc bt hM θ η d
  · exact ae_of_all _ fun _ _ => Zout_sum _ _

/-- Control of every finite critical mass gives a pointwise bound on
the fourth power of the omitted H¹ norm. No time regularity is used. -/
theorem interpolate (x : State) (P : Set Lattice) {C : ℝ}
    (cap : ∀ S : Finset Lattice, (∑ k ∈ S, length k * missing x P k ^ 2) ≤ C) :
    rest x P ^ 2 ≤ C * Zout x P := by
  have lim : Tendsto (fun S : Finset Lattice => ∑ k ∈ S, (length k * missing x P k) ^ 2)
      atTop (𝓝 (rest x P)) := rest_sum x P
  apply le_of_tendsto (lim.pow 2)
  refine Eventually.of_forall fun S => le_trans ?_ (mul_le_mul (cap S) (part_le S x P)
    (part_nn ..) (le_trans (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _)
      (sq_nonneg _)) (cap S)))
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  · exact fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  · intro k _
    exact le_of_eq (by ring)

private theorem finite_first (p : Prefix a g b H t u)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b H))
    (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η)
    (i : IntervalIntegrable (cost u g M) volume b t) (S : Finset Lattice) :
    let P := marked u b θ η M 1
    part 1 S (u t) (P t) + (∫ r in b..t, part 3 S (u r) (P r)) ≤
      (1-θ)⁻¹ ^ 2 * (X a + ∫ r in b..t, cost u g M r) := by
  intro P
  let x k := ‖a.val k‖
  let w k := heat b (length k) (x k) (fun r => source u g M r k)
  have g' := cg.mono (Icc_subset_Icc_right p.date.2)
  have iD (k) : IntervalIntegrable (fun r => source u g M r k) volume b t :=
    (((OutputMass.row_cont g' k).norm).intervalIntegrable_of_Icc p.date.1).add
      (cheap_integrable p.arc ⟨p.date.1,le_rfl⟩ M k)
  have budget := heat_finite p.date.1 iD i (fun r _ => source_bound u g hM r) x S
  have initial : ∑ k ∈ S, length k * x k ^ 2 ≤ X a :=
    ((X_sum a).summable.sum_le_tsum S (fun _ _ => mul_nonneg (norm_nonneg _)
      (sq_nonneg _))).trans_eq (X_sum a).tsum_eq
  have bound (n : ℕ) (r : ℝ) (hr : r ∈ Icc b t) :
      part n S (u r) (P r) ≤ (1-θ)⁻¹ ^ 2 * ∑ k ∈ S, length k ^ n * w k r ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h := below_free p.arc g' hθ hM hη hr k
    rw [free, p.init] at h
    have nn : 0 ≤ missing (u r) (P r) k := by unfold missing; split <;> simp
    change missing (u r) (P r) k ≤ (1-θ)⁻¹ * w k r at h
    have le := pow_le_pow_left₀ nn h 2
    rw [mul_pow] at le
    exact (mul_le_mul_of_nonneg_left le (pow_nonneg (show 0 ≤ length k from
      norm_nonneg _) n)).trans_eq (by ring)
  have top : ContinuousOn (fun r => ∑ k ∈ S, length k ^ 3 * w k r ^ 2) (uIcc b t) :=
    continuousOn_finsetSum _ fun k _ =>
      ((heat_law p.date.1 (iD k) (length k) (x k)).1.continuousOn.pow 2).const_mul _
  have integral := intervalIntegral.integral_mono_on p.date.1
    (part_integrable p.arc p.date.1 hM θ η 1 S)
    ((top.intervalIntegrable (μ := volume)).const_mul ((1-θ)⁻¹ ^ 2)) (bound 3)
  rw [intervalIntegral.integral_const_mul] at integral
  have joint := add_le_add (bound 1 t ⟨p.date.1,le_rfl⟩) integral
  simp only [pow_one, ← mul_add] at joint
  exact joint.trans (mul_le_mul_of_nonneg_left
    (budget.trans (add_le_add initial le_rfl)) (sq_nonneg _))

private theorem joint (a : State) (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b H))
    (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ C : ℝ, ∀ t u, Prefix a g b H t u →
      (∫ r in b..t, Zout (u r) (marked u b θ η M 1 r)) ≤ C ∧
      ∀ r ∈ Icc b t, ∀ S : Finset Lattice,
        (∑ k ∈ S, length k * missing (u r) (marked u b θ η M 1 r) k ^ 2) ≤ C := by
  obtain ⟨B,budget⟩ := source_cost a M cg
  let C := (1-θ)⁻¹ ^ 2 * (X a + B)
  have finite (t u) (p : Prefix a g b H t u) (S : Finset Lattice) :
      part 1 S (u t) (marked u b θ η M 1 t) +
        (∫ r in b..t, part 3 S (u r) (marked u b θ η M 1 r)) ≤ C := by
    obtain ⟨i,cap⟩ := budget t u p
    exact (finite_first p cg hθ hM hη i S).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl cap) (sq_nonneg _))
  refine ⟨C, fun t u p => ⟨?_, ?_⟩⟩
  · refine le_of_tendsto (part_limit p.arc p.date.1 hM θ η 1) (Eventually.of_forall fun S => ?_)
    exact (le_add_of_nonneg_left (part_nn ..)).trans (finite t u p S)
  · intro r hr S
    have bound := (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr.1
      fun _ _ => part_nn 3 S _ _)).trans (finite r u (p.restrict hr) S)
    simpa only [part, pow_one] using bound

/-- Equation (48) at depth one, uniformly over all attained prefixes.
The same constant bounds the integrated dissipation and the coefficient
in the interpolation estimate at every attained date. -/
theorem first (a : State) (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b H))
    (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ C : ℝ, ∀ t u, Prefix a g b H t u →
      (∫ r in b..t, Zout (u r) (marked u b θ η M 1 r)) ≤ C ∧
      ∀ r ∈ Icc b t, rest (u r) (marked u b θ η M 1 r) ^ 2 ≤
        C * Zout (u r) (marked u b θ η M 1 r) := by
  obtain ⟨C,h⟩ := joint a cg hθ hM hη
  exact ⟨C, fun t u p => ⟨(h t u p).1, fun r hr => interpolate _ _ ((h t u p).2 r hr)⟩⟩

/-- The three terms in (48) together. The date of the critical mass
can be any date in the same attained prefix. -/
theorem uniform (a : State) (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b H))
    (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ C : ℝ, ∀ t u, Prefix a g b H t u → ∀ r ∈ Icc b t,
      (∑' k, length k * missing (u r) (marked u b θ η M 1 r) k ^ 2) +
        (∫ v in b..t, Zout (u v) (marked u b θ η M 1 v) +
          rest (u v) (marked u b θ η M 1 v) ^ 2) ≤ C := by
  obtain ⟨C,h⟩ := joint a cg hθ hM hη
  refine ⟨C + (1+C)*C, fun t u p r hr => add_le_add ?_ ?_⟩
  · exact Real.tsum_le_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      ((h t u p).2 r hr)
  · obtain ⟨z,cap⟩ := h t u p
    have nn : 0 ≤ C := (intervalIntegral.integral_nonneg p.date.1 (fun _ _ => Zout_nn ..)).trans z
    have iz := RelayCost.Zout_integrable p.arc p.date.1 hM θ η 1
    have iy := RelayCost.rest_integrable p.arc p.date.1 hM θ η 1
    have small := intervalIntegral.integral_mono_on p.date.1 (iz.add iy)
      (iz.const_mul (1+C)) (fun v hv => by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl (interpolate _ _ (cap v hv)))
    rw [intervalIntegral.integral_const_mul] at small
    exact small.trans (mul_le_mul_of_nonneg_left z (by positivity))

end
end APulso.RelayFirst
