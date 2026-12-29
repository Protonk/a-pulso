import APulso.RelayEstimate
import APulso.RelayClip
import APulso.RelayFirst
import APulso.RelayDual

/-! Price the positive source in §1.33.5 for the two weights used in
§1.33.6. Each estimate uses the entire input arrays, even when the
conclusion is tested on only a finite set of outputs. -/

namespace APulso.RelaySourceCost
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime RelayArray RelayFirst RelayLate RelayMarks RelayOmitted
open SupplyConvolution SupplyBound Set MeasureTheory Filter
open scoped Classical
noncomputable section

variable {a : State} {u g : ℝ → State} {b H t θ η M r : ℝ} {q : Lattice → ℝ}
  {j y z : Arr}

def conv (x : State) (P : Set Lattice) (z : Lattice → ℝ) (k : Lattice) :=
  length k * ∑' p, missing x P p * z (k-p)

private theorem cancel (l x : ℝ) : l * (x^2 / l^2) = x^2 / l := by
  by_cases h : l = 0
  · simp [h]
  field_simp

/-- At both weights the coefficient of the middle norm is the H¹
cost of the first input. Use the dual convolution estimate for weak. -/
theorem convolution (x : State) (P : Set Lattice) (z : Lattice → ℝ) {Z : ℝ}
    (kind : q = weak ∨ q = length) (zero : z 0 = 0)
    (sz : HasSum (fun k => mid q k * z k ^ 2) Z) (S : Finset Lattice) :
    (∑ k ∈ S, q k * (conv x P z k ^ 2 / length k ^ 2)) ≤ 312 * (rest x P * Z) := by
  have za : missing x P 0 = 0 := by simp [missing, x.property.1.1]
  rcases kind with rfl | rfl
  · have iz : HasSum (fun k => z k ^ 2 / length k) Z := by
      refine sz.congr_fun (fun k => ?_)
      rw [mid, weak, ← cancel (length k) (z k)]
      ring
    obtain ⟨summ,cost⟩ := RelayDual.bound za zero (rest_sum x P) iz
    refine le_trans ?_ ((summ.sum_le_tsum S
      (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))).trans cost)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k _
    unfold weak conv
    by_cases e : length k = 0
    · simp [e]
    field_simp
  · have iz : HasSum (fun k => (length k * z k) ^ 2) Z := by
      refine sz.congr_fun (fun k => ?_)
      unfold mid
      ring
    obtain ⟨summ,cost⟩ := SupplyConvolution.bound za zero (rest_sum x P) iz
    refine le_trans ?_ ((summ.sum_le_tsum S
      (fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _))).trans cost)
    exact le_of_eq (Finset.sum_congr rfl fun k _ => cancel (length k) (conv x P z k))

private theorem combine (w : Weight q) (k : Lattice) (c l v h : ℝ) :
    q k * ((c*v + l*h)^2 / length k^2) ≤
      (2*c^2) * (v^2 / length k) + (2*l^2) * (q k * (h^2 / length k^2)) := by
  have sq : (c*v + l*h)^2 ≤ 2 * (c*v)^2 + 2 * (l*h)^2 := by
    nlinarith only [sq_nonneg (c*v-l*h)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sq (sq_nonneg _))
    (w.nn k)).trans ?_
  calc
    _ = (2*c^2) * (q k * (v^2 / length k^2)) +
        (2*l^2) * (q k * (h^2 / length k^2)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (w.le k)
        (div_nonneg (sq_nonneg v) (sq_nonneg _))).trans_eq (cancel _ _))
      (by positivity)) le_rfl

private theorem add_mass {Z T : ℝ} {m : Lattice → ℝ} (n : ∀ k, 0 ≤ m k)
    (x z : Lattice → ℝ)
    (sx : HasSum (fun k => m k * x k ^ 2) Z)
    (sz : HasSum (fun k => m k * z k ^ 2) T) :
    (∑' k, m k * (x k + z k) ^ 2) ≤ 2 * (Z + T) := by
  have ss := (sx.add sz).mul_left 2
  have le (k : Lattice) : m k * (x k + z k)^2 ≤ 2 * (m k * x k ^ 2 + m k * z k ^ 2) := by
    nlinarith only [mul_nonneg (n k) (sq_nonneg (x k - z k))]
  have summ := Summable.of_nonneg_of_le (fun _ => mul_nonneg (n _) (sq_nonneg _))
    le ss.summable
  exact hasSum_le le summ.hasSum ss

private theorem start (w : Weight q) (x : State) (c : ℝ) (S : Finset Lattice) :
    (∑ k ∈ S, q k * (c * ‖x.val k‖) ^ 2) ≤ c^2 * RelayRoots.X x := by
  have init := RelayRoots.X_sum x
  have cap := (init.summable.sum_le_tsum S
    (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans_eq init.tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (sq_nonneg c))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ =>
    (mul_le_mul_of_nonneg_right (w.le k) (sq_nonneg _)).trans_eq (by unfold length; ring)

private def drive (u g : ℝ → State) (b θ η M c l : ℝ) (d : ℕ) (z : Arr) : Arr :=
  fun r k => c * source u g M r k + l * conv (u r) (marked u b θ η M d r) (z r) k

private theorem source_integrable (arc : Arc u (fun r => (g r).val) b t)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b t)) (bt : b ≤ t) (M : ℝ)
    (k : Lattice) : IntervalIntegrable (fun r => source u g M r k) volume b t :=
  ((OutputMass.row_cont cg k).norm.intervalIntegrable_of_Icc bt).add
    (cheap_integrable arc ⟨bt,le_rfl⟩ M k)

private theorem heat_eq (u g : ℝ → State) (b θ η M : ℝ) (d : ℕ) (z : Arr) (r : ℝ) (k : Lattice)
    (isrc : IntervalIntegrable (fun v => source u g M v k) volume b r)
    (ic : IntervalIntegrable (fun v => conv (u v) (marked u b θ η M d v) (z v) k) volume b r) :
    free u g b θ M r k + 32 * K u b θ η M d z r k =
      heat b (length k) ((1-θ)⁻¹ * ‖(u b).val k‖)
        (fun v => drive u g b θ η M (1-θ)⁻¹ (32*(2/(η*(1-θ)))) d z v k) r := by
  let c := (1-θ)⁻¹
  let l := 32 * (2/(η*(1-θ)))
  let w := RelayKernel.weight (length k) r
  let A v := w v * source u g M v k
  let B v := w v * conv (u v) (marked u b θ η M d v) (z v) k
  have cw := (RelayKernel.continuous (length k) r).continuousOn (s := uIcc b r)
  have ia : IntervalIntegrable A volume b r := isrc.continuousOn_mul cw
  have ib : IntervalIntegrable B volume b r := ic.continuousOn_mul cw
  have eq : (fun v => w v * drive u g b θ η M c l d z v k) =
      (fun v => c * A v + l * B v) := by
    funext v
    unfold drive A B
    ring
  change c * (w b * ‖(u b).val k‖ + ∫ v in b..r, A v) + 32 *
      (2/(η*(1-θ)) * ∫ v in b..r, B v) =
    w b * (c * ‖(u b).val k‖) + ∫ v in b..r, w v * drive u g b θ η M c l d z v k
  rw [eq, intervalIntegral.integral_add (ia.const_mul c) (ib.const_mul l),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold l
  ring

private theorem charge (w : Weight q) (kind : q = weak ∨ q = length)
    (cj : Controlled u b t j) (cy : Controlled u b t y) (hr : r ∈ Icc b t)
    (hM : 0 ≤ M) (g : ℝ → State) (θ η c l : ℝ) (d : ℕ) (S : Finset Lattice) :
    (∑ k ∈ S, q k * (drive u g b θ η M c l d (j+y) r k ^ 2 / length k ^ 2)) ≤
      2*c^2 * cost u g M r + 1248*l^2 * rest (u r) (marked u b θ η M d r) *
        (mass (mid q) j r + mass (mid q) y r) := by
  let P := marked u b θ η M d r
  have cz := cj.add cy
  have basic := source_bound u g hM r S
  have cv := convolution (u r) P ((j+y) r) kind (cz.zero hr) (cz.sum w.half hr) S
  have mid_le : mass (mid q) (j+y) r ≤ 2 * (mass (mid q) j r + mass (mid q) y r) :=
    add_mass w.half.nn (j r) (y r) (cj.sum w.half hr) (cy.sum w.half hr)
  have nr : 0 ≤ rest (u r) P := tsum_nonneg fun _ => sq_nonneg _
  have less := cv.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left mid_le nr) (by norm_num))
  refine le_trans (Finset.sum_le_sum fun k _ =>
    combine w k c l (source u g M r k) (conv (u r) P ((j+y) r) k)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left basic (by positivity)) ?_
  exact (mul_le_mul_of_nonneg_left less (show 0 ≤ 2*l^2 by positivity)).trans_eq
    (by unfold P; ring)

private theorem time_cost {L A J : ℝ → ℝ} {F R T : ℝ}
    (il : IntervalIntegrable L volume b t)
    (ia : IntervalIntegrable (fun r => A r ^ 2) volume b t)
    (ij : IntervalIntegrable (fun r => J r ^ 2) volume b t)
    (hl : (∫ r in b..t, L r) ≤ F) (ha : (∫ r in b..t, A r ^ 2) ≤ R)
    (hj : (∫ r in b..t, J r ^ 2) ≤ T) (c δ : ℝ) :
    (∫ r in b..t, 2*c^2 * L r + (δ*A r)^2 + J r ^ 2) ≤ 2*c^2 * F + δ^2 * R + T := by
  simp only [mul_pow]
  rw [intervalIntegral.integral_add ((il.const_mul _).add (ia.const_mul _)) ij,
    intervalIntegral.integral_add (il.const_mul _) (ia.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
    (mul_le_mul_of_nonneg_left ha (sq_nonneg _))) hj

/-- The constants are chosen before the prefix, weight, and controlled
arrays. The two inputs of the time budget are the previous omissions
and the extra array j used in the bound on y. -/
theorem uniform (a : State) (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b H))
    (_hθ : θ < 1) (hM : 0 ≤ M) (_hη : 0 < η) (d : ℕ) (R J : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u, Prefix a g b H t u →
      ∀ q : Lattice → ℝ, (q = weak ∨ q = length) → ∀ j y : Arr,
      Controlled u b t j → Controlled u b t y →
      (∫ r in b..t, rest (u r) (marked u b θ η M d r) ^ 2) ≤ R →
      (∫ r in b..t, mass (mid q) j r ^ 2) ≤ J →
      (∀ r ∈ Icc b t, ∀ k, y r k ≤ free u g b θ M r k + 32 * K u b θ η M d (j+y) r k) →
      (∀ r ∈ Icc b t, mass q y r ≤ C) ∧ (∫ r in b..t, mass (top q) y r) ≤ C := by
  obtain ⟨F,cap⟩ := source_cost a M cg
  let c := (1-θ)⁻¹
  let l := 32 * (2/(η*(1-θ)))
  let δ := 1248*l^2
  let C := c^2 * RelayRoots.X a
  let N := 2*c^2 * F + δ^2 * R + J
  let U := (C+N) * Real.exp N
  refine ⟨max 0 (2*U), le_max_left .., ?_⟩
  intro t u p q kind j y cj cy ir ij below
  have w : Weight q := by
    rcases kind with rfl | rfl
    · exact weak_weight
    · exact strong_weight
  let L v := 2*c^2 * cost u g M v
  let Y v := rest (u v) (marked u b θ η M d v)
  let A v := δ * Y v
  let D := drive u g b θ η M c l d (j+y)
  let x k := c * ‖(u b).val k‖
  have isrc := source_integrable p.arc (cg.mono (Icc_subset_Icc_right p.date.2)) p.date.1 M
  have ic {r : ℝ} (hr : r ∈ Icc b t) :=
    RelayClip.conv_integrable p.arc hr hM θ η d (cj.add cy)
  have hi (r) (hr : r ∈ Icc b t) (k) :
      y r k ≤ heat b (length k) (x k) (fun v => D v k) r := by
    have incl : uIcc b r ⊆ uIcc b t := by
      rw [uIcc_of_le hr.1, uIcc_of_le p.date.1]
      exact Icc_subset_Icc_right hr.2
    exact (below r hr k).trans_eq (heat_eq u g b θ η M d (j+y) r k
      ((isrc k).mono_set incl) (ic hr k))
  have hc : 0 ≤ C := mul_nonneg (sq_nonneg _) (RelayRoots.X_nn _)
  have initial (S : Finset Lattice) : (∑ k ∈ S, q k * x k ^ 2) ≤ C := by
    unfold x
    rw [p.init]
    exact start w a c S
  have iD (k) : IntervalIntegrable (fun v => D v k) volume b t :=
    ((isrc k).const_mul c).add ((ic ⟨p.date.1,le_rfl⟩ k).const_mul l)
  have nL (v) (_ : v ∈ Icc b t) : 0 ≤ L v := by
    have n : 0 ≤ cost u g M v := by
      simpa using source_bound u g hM v ∅
    exact mul_nonneg (by positivity) n
  obtain ⟨iF,fb⟩ := cap t u p
  have iy : IntervalIntegrable (fun r => Y r ^ 2) volume b t :=
    RelayCost.rest_integrable p.arc p.date.1 hM θ η d
  have iA : IntervalIntegrable (fun r => A r ^ 2) volume b t := by
    simpa only [A, mul_pow] using iy.const_mul (δ^2)
  have iJ := cj.square p.arc p.date.1 w.half
  have pay : (∫ r in b..t, L r + A r ^ 2 + mass (mid q) j r ^ 2) ≤ N :=
    time_cost (A := Y) (J := mass (mid q) j) iF iy iJ fb ir ij c δ
  have out := RelayEstimate.bound (L := L) (A := A) (J := mass (mid q) j)
    p.arc p.date.1 cy w hi hc initial iD (fun _ hr => charge w kind cj cy hr hM g θ η c l d)
    nL (iF.const_mul _) iA iJ pay
  have hu : U ≤ max 0 (2*U) := by
    rcases le_total U 0 with h | h
    · exact h.trans (le_max_left ..)
    · exact (show U ≤ 2*U by linarith).trans (le_max_right ..)
  exact ⟨fun v hv => (out.1 v hv).trans hu, out.2.trans (le_max_right ..)⟩

end
end APulso.RelaySourceCost
