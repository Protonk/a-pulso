import APulso.RelayArray
import APulso.RelayFirst

/-! The common heat estimate of §1.33.5 on a compact attained prefix.
The controlled array may sit below the heat calculation and need
only be measurable in each row. -/

namespace APulso.RelayEstimate
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime RelayArray RelayFirst
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section

variable {s b C N : ℝ} {u : ℝ → State} {f : ℝ → Coeffs} {q x : Lattice → ℝ}
  {y D : Arr} {L A J : ℝ → ℝ}

private theorem weighted_row {a l z : ℝ} {d : ℝ → ℝ} (sb : s ≤ b)
    (ha : 0 ≤ a) (al : a ≤ l)
    (i : IntervalIntegrable d volume s b)
    (i2 : IntervalIntegrable (fun r => a * (d r ^ 2 / l ^ 2)) volume s b) :
    a * heat s l z d b ^ 2 + (∫ r in s..b, a * l ^ 2 * heat s l z d r ^ 2) ≤
      a * z ^ 2 + ∫ r in s..b, a * (d r ^ 2 / l ^ 2) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  have hl := h.trans_le al
  have iF : IntervalIntegrable (fun r => (d r / l) ^ 2) volume s b := by
    simpa only [div_pow, mul_div_cancel_left₀ _ h.ne'] using i2.div_const a
  have law := heat_law sb i l z
  have energy := RelayHeat.row (l := l) (f := fun r => d r / l) sb law.1 iF (by
    simpa only [mul_div_cancel₀ _ hl.ne'] using law.2)
  have start : heat s l z d s = z := by simp [heat, RelayKernel.paid, RelayKernel.weight]
  have out := mul_le_mul_of_nonneg_left energy ha
  rw [start, mul_add, mul_add, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul] at out
  simpa only [div_pow, mul_assoc] using out

private theorem finite {B : ℝ → ℝ} (sb : s ≤ b)
    (nn : ∀ r ∈ Icc s b, ∀ k, 0 ≤ y r k)
    (meas : ∀ k, AEStronglyMeasurable (fun r => y r k) (volume.restrict (Icc s b)))
    (w : Weight q)
    (below : ∀ r ∈ Icc s b, ∀ k, y r k ≤ heat s (length k) (x k) (fun t => D t k) r)
    (initial : ∀ S : Finset Lattice, (∑ k ∈ S, q k * x k ^ 2) ≤ C)
    (iD : ∀ k, IntervalIntegrable (fun t => D t k) volume s b)
    (iB : IntervalIntegrable B volume s b)
    (cost : ∀ r ∈ Icc s b, ∀ S : Finset Lattice,
      (∑ k ∈ S, q k * (D r k ^ 2 / length k ^ 2)) ≤ B r)
    (S : Finset Lattice) :
    (∑ k ∈ S, q k * y b k ^ 2) + (∫ r in s..b, ∑ k ∈ S, top q k * y r k ^ 2) ≤
      C + ∫ r in s..b, B r := by
  let bill k r := q k * (D r k ^ 2 / length k ^ 2)
  let z k := heat s (length k) (x k) (fun t => D t k)
  have i2 k : IntervalIntegrable (bill k) volume s b := by
    have m := ((intervalIntegrable_iff_integrableOn_Icc_of_le sb).mp (iD k)).aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le sb] at iB ⊢
    apply Integrable.mono_nonneg iB
    · unfold bill
      simp only [div_eq_mul_inv]
      exact ((m.pow 2).mul aestronglyMeasurable_const).const_mul _
    · exact Eventually.of_forall fun r => mul_nonneg (w.nn k) (div_nonneg (sq_nonneg _)
        (sq_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      simpa [bill] using cost r hr {k}
  have total : IntervalIntegrable (fun r => ∑ k ∈ S, bill k r) volume s b := by
    rw [show (fun r => ∑ k ∈ S, bill k r) = ∑ k ∈ S, bill k from
      funext fun r => (Finset.sum_apply r S bill).symm]
    exact IntervalIntegrable.sum S (f := bill) (fun k _ => i2 k)
  have it k : IntervalIntegrable (fun r => top q k * z k r ^ 2) volume s b :=
    (((heat_law sb (iD k) (length k) (x k)).1.continuousOn.pow 2).intervalIntegrable
      (μ := volume)).const_mul _
  have pos (k) : 0 ≤ top q k := mul_nonneg (w.nn k) (sq_nonneg _)
  have le k r (hr : r ∈ Icc s b) : top q k * y r k ^ 2 ≤ top q k * z k r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn r hr k) (below r hr k) 2) (pos k)
  have iy k : IntervalIntegrable (fun r => top q k * y r k ^ 2) volume s b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le sb]
    apply Integrable.mono_nonneg ((intervalIntegrable_iff_integrableOn_Icc_of_le sb).mp (it k))
    · exact ((meas k).pow 2).const_mul _
    · exact Eventually.of_forall fun _ => mul_nonneg (pos k) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using le k r hr
  refine le_trans ?_ (add_le_add (initial S) (intervalIntegral.integral_mono_on sb total iB
    (fun r hr => cost r hr S)))
  rw [intervalIntegral.integral_finsetSum (s := S) (f := fun k r => top q k * y r k ^ 2)
    (fun k _ => iy k), intervalIntegral.integral_finsetSum (s := S) (f := bill) (fun k _ => i2 k),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have endpt := right_mem_Icc.mpr sb
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nn b endpt k) (below b endpt k) 2) (w.nn k))
    (intervalIntegral.integral_mono_on sb (iy k) (it k) (le k))).trans
    (weighted_row sb (w.nn k) (w.le k) (iD k) (i2 k))

/-- Continuity of X is unnecessary here. The integrating factor sees
the integral of F * X, even at a jump of the controlled array. -/
private theorem uniform {X G H F : ℝ → ℝ} (sb : s ≤ b) (hc : 0 ≤ C)
    (iG : IntervalIntegrable G volume s b)
    (iH : IntervalIntegrable H volume s b)
    (iF : IntervalIntegrable F volume s b)
    (iFX : IntervalIntegrable (fun r => F r * X r) volume s b)
    (nX : ∀ r, 0 ≤ X r) (nG : ∀ r, 0 ≤ G r) (nF : ∀ r, 0 ≤ F r)
    (le : ∀ r ∈ Icc s b, F r ≤ H r)
    (budget : (∫ r in s..b, H r) ≤ N)
    (step : ∀ t ∈ Icc s b, X t + (∫ r in s..t, G r) ≤
      C + ∫ r in s..t, H r + (1/2) * G r + F r * X r) :
    (∀ t ∈ Icc s b, X t ≤ (C + N) * Real.exp N) ∧
      (∫ r in s..b, G r) ≤ 2 * ((C + N) * Real.exp N) := by
  have small := (intervalIntegral.integral_mono_on sb iF iH le).trans budget
  have nN := (intervalIntegral.integral_nonneg sb fun r _ => nF r).trans small
  have half := iG.const_mul (1/2 : ℝ)
  have reduced t (ht : t ∈ Icc s b) :
      X t + (1/2) * (∫ r in s..t, G r) ≤ C + N + ∫ r in s..t, F r * X r := by
    have incl : uIcc s t ⊆ uIcc s b := by
      rw [uIcc_of_le ht.1, uIcc_of_le sb]
      exact Icc_subset_Icc_right ht.2
    have paid : (∫ r in s..t, H r) ≤ N := by
      refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ iH).trans budget
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (nF r).trans (le r ⟨hr.1.le, hr.2⟩)
    have h := step t ht
    rw [intervalIntegral.integral_add ((iH.add half).mono_set incl) (iFX.mono_set incl),
      intervalIntegral.integral_add (iH.mono_set incl) (half.mono_set incl),
      intervalIntegral.integral_const_mul] at h
    linarith only [h, paid]
  have drop t (ht : t ∈ Icc s b) :
      X t ≤ C + N + ∫ r in s..t, F r * X r :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg ht.1 fun r _ => nG r))).trans (reduced t ht)
  have total := (SupplyEnergy.gronwall sb iF iFX (fun r _ => nF r) drop).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr small) (add_nonneg hc nN))
  constructor
  · intro t ht
    exact (drop t ht).trans ((add_le_add le_rfl
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun r => mul_nonneg (nF r) (nX r)) iFX)).trans total)
  · linarith only [reduced b (right_mem_Icc.mpr sb), nX b, total]

private theorem product_integrable {X K : ℝ → ℝ} (sb : s ≤ b)
    (iX : IntervalIntegrable X volume s b)
    (iA : IntervalIntegrable (fun r => A r ^ 2) volume s b)
    (nX : ∀ r, 0 ≤ X r)
    (ck : ContinuousOn K (Icc s b)) (le : ∀ r ∈ Icc s b, X r ≤ K r) :
    IntervalIntegrable (fun r => A r ^ 2 * X r) volume s b := by
  have upper := iA.mul_continuousOn (by rwa [uIcc_of_le sb] : ContinuousOn K (uIcc s b))
  refine upper.mono_fun' (iA.aestronglyMeasurable_restrict_uIoc.mul
    iX.aestronglyMeasurable_restrict_uIoc) ?_
  rw [uIoc_of_le sb]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (nX r))]
  exact mul_le_mul_of_nonneg_left (le r ⟨hr.1.le, hr.2⟩) (sq_nonneg _)

/-- Exhaust finite sets of rows *after* estimating the source against
the full intermediate mass. Clipping the iterate only changes the
pointwise comparison with the heat row. -/
theorem bound (arc : Arc u f s b) (sb : s ≤ b) (cy : Controlled u s b y) (w : Weight q)
    (below : ∀ r ∈ Icc s b, ∀ k, y r k ≤ heat s (length k) (x k) (fun t => D t k) r)
    (hc : 0 ≤ C) (initial : ∀ S : Finset Lattice, (∑ k ∈ S, q k * x k ^ 2) ≤ C)
    (iD : ∀ k, IntervalIntegrable (fun t => D t k) volume s b)
    (source : ∀ r ∈ Icc s b, ∀ S : Finset Lattice,
      (∑ k ∈ S, q k * (D r k ^ 2 / length k ^ 2)) ≤
        L r + A r * (J r + mass (mid q) y r))
    (nL : ∀ r ∈ Icc s b, 0 ≤ L r)
    (iL : IntervalIntegrable L volume s b)
    (iA : IntervalIntegrable (fun r => A r ^ 2) volume s b)
    (iJ : IntervalIntegrable (fun r => J r ^ 2) volume s b)
    (budget : (∫ r in s..b, L r + A r ^ 2 + J r ^ 2) ≤ N) :
    (∀ t ∈ Icc s b, mass q y t ≤ (C + N) * Real.exp N) ∧
      (∫ r in s..b, mass (top q) y r) ≤ 2 * ((C + N) * Real.exp N) := by
  let X := mass q y
  let G := mass (top q) y
  let H r := L r + A r ^ 2 + J r ^ 2
  let B r := H r + (1/2) * G r + A r ^ 2 * X r
  have nX := mass_nn w.base y
  have nG := mass_nn w.full y
  have iG := cy.integrable arc sb w.full
  have iH : IntervalIntegrable H volume s b := (iL.add iA).add iJ
  obtain ⟨K,ck,le⟩ := cy.majorant arc w.base
  have iAX := product_integrable sb (cy.integrable arc sb w.base) iA nX ck le
  have iB : IntervalIntegrable B volume s b := (iH.add (iG.const_mul _)).add iAX
  have cost r (hr : r ∈ Icc s b) (S : Finset Lattice) :
      (∑ k ∈ S, q k * (D r k ^ 2 / length k ^ 2)) ≤ B r := by
    refine (source r hr S).trans ?_
    have h := RelayHeat.absorb (A := A r) (J := J r) (nX r) (nG r) (cy.interpolate w hr)
    unfold B H X G
    linarith only [h]
  refine uniform sb hc iG iH iA iAX nX nG (fun _ => sq_nonneg _)
    (fun r hr => (le_add_of_nonneg_left (nL r hr)).trans
      (le_add_of_nonneg_right (sq_nonneg _))) budget ?_
  intro t ht
  have sub : Icc s t ⊆ Icc s b := Icc_subset_Icc_right ht.2
  have incl : uIcc s t ⊆ uIcc s b := by rw [uIcc_of_le ht.1, uIcc_of_le sb]; exact sub
  have ct := cy.restrict le_rfl ht.2
  refine le_of_tendsto (Tendsto.add (cy.sum w.base ht)
    (ct.limit (arc.restrict le_rfl ht.2) ht.1 w.full)) (Eventually.of_forall fun S => ?_)
  exact finite ht.1 ct.nn ct.meas w (fun r hr => below r (sub hr)) initial
    (fun k => (iD k).mono_set incl) (iB.mono_set incl) (fun r hr => cost r (sub hr)) S

end
end APulso.RelayEstimate
