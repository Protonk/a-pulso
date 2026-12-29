import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

/-! Integrated energy comparison with an integrable coefficient.
The exponential estimate keeps the terminal energy and the dissipation
together. The scalar coefficient can come from time-dependent masks. -/

namespace APulso.SupplyEnergy
open Set MeasureTheory Real Filter

variable {s b C K : ℝ} {F G X : ℝ → ℝ}

/-- On the nonnegative half-line the integrating factor contracts distances. -/
private theorem factor_dist {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (exp (-x)) (exp (-y)) ≤ dist x y := by
  have side (a b : ℝ) (ha : 0 ≤ a) : exp (-a) - exp (-b) ≤ |a-b| := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
    rw [← exp_add, show -a + (a-b) = -b by linarith] at h
    calc
      _ ≤ exp (-a) * (-(a-b)) := by linarith only [h]
      _ ≤ exp (-a) * |a-b| := mul_le_mul_of_nonneg_left (neg_le_abs _) (exp_pos _).le
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have rev := side y x hy
  rw [abs_sub_comm] at rev
  exact ⟨by linarith only [rev], side x y hx⟩

private theorem factor_ac (ac : AbsolutelyContinuousOnInterval F s b)
    (nn : ∀ t ∈ uIcc s b, 0 ≤ F t) :
    AbsolutelyContinuousOnInterval (fun t => exp (-F t)) s b := by
  rw [absolutelyContinuousOnInterval_iff] at ac ⊢
  intro ε pos
  obtain ⟨δ, hd, bound⟩ := ac ε pos
  refine ⟨δ, hd, fun E hE small => lt_of_le_of_lt ?_ (bound E hE small)⟩
  exact Finset.sum_le_sum fun i hi =>
    factor_dist (nn _ (hE.1 i hi).1) (nn _ (hE.1 i hi).2)

/-- Integral Grönwall. Only the two displayed integrands must be
integrable, so X need not be differentiable or continuous. -/
theorem gronwall (sb : s ≤ b) (iF : IntervalIntegrable F volume s b)
    (iFX : IntervalIntegrable (fun t => F t * X t) volume s b)
    (nF : ∀ t ∈ Icc s b, 0 ≤ F t)
    (le : ∀ t ∈ Icc s b, X t ≤ C + ∫ v in s..t, F v * X v) :
    C + (∫ t in s..b, F t * X t) ≤ C * exp (∫ t in s..b, F t) := by
  let A t := ∫ v in s..t, F v
  let B t := C + ∫ v in s..t, F v * X v
  let Y t := exp (-A t) * B t
  have start : s ∈ uIcc s b := by simp
  have nA (t) (ht : t ∈ uIcc s b) : 0 ≤ A t := by
    rw [uIcc_of_le sb] at ht
    exact intervalIntegral.integral_nonneg ht.1 fun v hv =>
      nF v (Icc_subset_Icc_right ht.2 hv)
  have ca := factor_ac (iF.absolutelyContinuousOnInterval_intervalIntegral start) nA
  have cc : AbsolutelyContinuousOnInterval (fun _ => C) s b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have cb := cc.fun_add (iFX.absolutelyContinuousOnInterval_intervalIntegral start)
  have cy : AbsolutelyContinuousOnInterval Y s b := ca.fun_mul cb
  have slope : deriv Y ≤ᵐ[volume.restrict (Icc s b)] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae iF.ae_hasDerivAt_integral,
      ae_restrict_of_ae iFX.ae_hasDerivAt_integral] with t ht da db
    have mem : t ∈ uIcc s b := by rwa [uIcc_of_le sb]
    have dA : HasDerivAt A (F t) t := da mem s start
    have dB : HasDerivAt B (F t * X t) t := (db mem s start).const_add C
    have dy := dA.neg.exp.fun_mul dB
    simp only [Pi.neg_apply] at dy
    change deriv (fun t => exp (-A t) * B t) t ≤ 0
    rw [dy.deriv]
    have h : X t ≤ B t := le t ht
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (exp_pos (-A t)).le (nF t ht))]
  have dec := intervalIntegral.integral_mono_ae_restrict sb cy.intervalIntegrable_deriv
    intervalIntegrable_const slope
  rw [cy.integral_deriv_eq_sub, intervalIntegral.integral_zero, sub_nonpos] at dec
  have endpt : exp (-A b) * B b ≤ C := dec.trans_eq (by simp [Y, A, B])
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_comm _ C] at endpt
  exact endpt

/-- The terminal dissipation can be kept on the left of the exponential
bound. The coefficient F may be merely integrable. -/
theorem energy (sb : s ≤ b) (cX : ContinuousOn X (Icc s b))
    (iF : IntervalIntegrable F volume s b) (iG : IntervalIntegrable G volume s b)
    (nF : ∀ t ∈ Icc s b, 0 ≤ F t) (nG : ∀ t ∈ Icc s b, 0 ≤ G t)
    (budget : ∀ t ∈ Icc s b,
      X t + (∫ v in s..t, G v) ≤ C + ∫ v in s..t, F v * X v) :
    X b + (∫ t in s..b, G t) ≤ C * exp (∫ t in s..b, F t) := by
  refine (budget b (right_mem_Icc.mpr sb)).trans (gronwall sb iF
    (iF.mul_continuousOn (by rwa [uIcc_of_le sb])) nF ?_)
  intro t ht
  have ig : IntervalIntegrable G volume s t :=
    iG.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le sb]; exact Icc_subset_Icc_right ht.2)
  have nn : 0 ≤ ∫ r in s..t, G r := by
    simpa using intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const ig
      (fun r hr => nG r (Icc_subset_Icc_right ht.2 hr))
  exact (le_add_of_nonneg_right nn).trans (budget t ht)

/-- Uniform estimates over the prefix in terms of a single bound K
for the integral of F. -/
theorem uniform (sb : s ≤ b) (hc : 0 ≤ C) (cX : ContinuousOn X (Icc s b))
    (iF : IntervalIntegrable F volume s b) (nF : ∀ t ∈ Icc s b, 0 ≤ F t)
    (iG : IntervalIntegrable G volume s b) (nG : ∀ t ∈ Icc s b, 0 ≤ G t)
    (nX : ∀ t ∈ Icc s b, 0 ≤ X t)
    (mass : (∫ t in s..b, F t) ≤ K)
    (budget : ∀ t ∈ Icc s b,
      X t + (∫ v in s..t, G v) ≤ C + ∫ v in s..t, F v * X v) :
    (∀ t ∈ Icc s b, X t ≤ C * exp K) ∧ (∫ t in s..b, G t) ≤ C * exp K := by
  have joint (t) (ht : t ∈ Icc s b) : X t + (∫ r in s..t, G r) ≤ C * exp K := by
    have sub : Icc s t ⊆ Icc s b := Icc_subset_Icc_right ht.2
    have incl : uIcc s t ⊆ uIcc s b := by rw [uIcc_of_le ht.1, uIcc_of_le sb]; exact sub
    have bound : (∫ r in s..t, F r) ≤ K := by
      refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ iF).trans mass
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using nF r ⟨hr.1.le, hr.2⟩
    refine (energy ht.1 (cX.mono sub)
      (iF.mono_set incl) (iG.mono_set incl)
      (fun r hr => nF r (sub hr)) (fun r hr => nG r (sub hr))
      (fun r hr => budget r (sub hr))).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr bound) hc
  have last := right_mem_Icc.mpr sb
  refine ⟨fun t ht => ?_, (le_add_of_nonneg_left (nX b last)).trans (joint b last)⟩
  refine (le_add_of_nonneg_right ?_).trans (joint t ht)
  exact intervalIntegral.integral_nonneg ht.1 (fun r hr => nG r (Icc_subset_Icc_right ht.2 hr))

/-- Apply this with J the first-order norm. Interpolation gives
J^4 ≤ X G and the same uniform bound controls sup X and ∫ G. -/
theorem fourth {J : ℝ → ℝ} (sb : s ≤ b) (hK : 0 ≤ K)
    (iG : IntervalIntegrable G volume s b)
    (mJ : AEStronglyMeasurable (fun t => J t ^ 4) (volume.restrict (Ioc s b)))
    (nG : ∀ t ∈ Icc s b, 0 ≤ G t) (interp : ∀ t ∈ Icc s b, J t ^ 4 ≤ X t * G t)
    (sup : ∀ t ∈ Icc s b, X t ≤ K) (total : (∫ t in s..b, G t) ≤ K) :
    IntervalIntegrable (fun t => J t ^ 4) volume s b ∧
      (∫ t in s..b, J t ^ 4) ≤ K ^ 2 := by
  have rate (t) (ht : t ∈ Icc s b) : J t ^ 4 ≤ K * G t :=
    (interp t ht).trans (mul_le_mul_of_nonneg_right (sup t ht) (nG t ht))
  have iJ : IntervalIntegrable (fun t => J t ^ 4) volume s b := by
    apply (iG.const_mul K).mono_fun'
    · rwa [uIoc_of_le sb]
    · rw [uIoc_of_le sb]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ J t ^ 4)]
      exact rate t ⟨ht.1.le, ht.2⟩
  refine ⟨iJ, ?_⟩
  rw [pow_two]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total hK)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on sb iJ (iG.const_mul K) rate

end APulso.SupplyEnergy
