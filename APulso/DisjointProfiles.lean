import APulso.SmoothCircle
import APulso.Separate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Disjoint smooth supports supply a single pair for all orders. -/

namespace APulso.Slice.CircleData
open AddCircle MeasureTheory Real Filter
open scoped ContDiff ComplexConjugate Topology
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

private theorem integrable (v : RingMap) : Integrable v haarAddCircle :=
  v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def read (j : ℤ) : RingMap →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v => fourierCoeff v j
      map_add' := fun v w => congrFun (fourierCoeff.add (integrable v) (integrable w)) j
      map_smul' := fun c v => fourierCoeff.const_smul v c j }
    1 (fun v => by simpa using Profile.coeff_bound v j)

private theorem shift (j p : ℤ) (v : RingMap) :
    fourierCoeff (fourier p * v : RingMap) j = fourierCoeff v (j-p) := by
  simp only [fourierCoeff,ContinuousMap.mul_apply,smul_eq_mul,
    show -(j-p) = -j + p by omega,fourier_add,mul_assoc]

namespace Profile
variable (u v : Profile)

theorem product (j : ℤ) :
    HasSum (fun p : ℤ => u.coeff p * v.coeff (j-p)) (fourierCoeff (u.circle * v.circle : RingMap) j) := by
  have s := hasSum_fourier_series_of_summable (f := u.circle) (summable_norm_iff.mp u.rapid.mass)
  apply ((read j).hasSum (s.mul_right v.circle)).congr_fun
  intro p
  symm
  change fourierCoeff ((u.coeff p • fourier p) * v.circle : RingMap) j = _
  rw [smul_mul_assoc]
  exact (fourierCoeff.const_smul (fourier p * v.circle : RingMap) _ j).trans
    (congrArg (u.coeff p * ·) (shift j p _))

/-- At each point where the second primitive is nonzero, the first
vanishes on a neighborhood. -/
theorem apart (sep : ∀ y, v.val y ≠ 0 → u.val =ᶠ[𝓝 y] fun _ => 0) :
    Apart u.coeff v.coeff := by
  intro j P
  induction P using Polynomial.induction_on' with
  | add P Q h k =>
    simpa only [Polynomial.eval_add,add_mul,zero_add] using h.add k
  | monomial n c =>
    have zero : (u.step n).circle * v.circle = 0 := by
      ext x
      let y : ℝ := (equivIoc (2*π) 0 x).val
      change (u.step n).val y * v.val y = 0
      by_cases h : v.val y = 0
      · rw [h,mul_zero]
      rw [step_val,(sep y h).iteratedDeriv_eq n,iteratedDeriv_const]
      simp
    have s := ((u.step n).product v j).mul_left (c / Complex.I^n)
    rw [zero,show fourierCoeff (0 : RingMap) j = 0 by simp [fourierCoeff],mul_zero] at s
    apply s.congr_fun
    intro p
    rw [step_coeff,Polynomial.eval_monomial,mul_pow]
    field_simp

theorem real_coeff (re : ∀ x, conj (u.val x) = u.val x) (p : ℤ) :
    u.coeff (-p) = conj (u.coeff p) := by
  have real (x : AddCircle (2*π)) : conj (u.circle x) = u.circle x := re _
  simp only [coeff,fourierCoeff,← integral_conj,smul_eq_mul,map_mul,real,← fourier_neg]

theorem positive (nn : ∀ x, 0 ≤ (u.val x).re)
    {a : ℝ} (ha : a ∈ Set.Ioc 0 (0+2*π)) (pos : 0 < (u.val a).re) : 0 < (u.coeff 0).re := by
  have nonneg : 0 ≤ fun x => (u.circle x).re := fun _ => nn _
  have hp : (u.circle (a : AddCircle (2*π))).re ≠ 0 := by
    change (liftIoc (2*π) 0 u.val ↑a).re ≠ 0
    rw [liftIoc_coe_apply ha]
    exact pos.ne'
  have int := integrable u.circle
  have e : u.coeff 0 = ∫ x, u.circle x ∂haarAddCircle := by simp [coeff,fourierCoeff]
  rw [e]
  change 0 < Complex.reCLM _
  rw [← Complex.reCLM.integral_comp_comm int]
  exact integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp u.circle.continuous) int.re nonneg hp

end Profile

/-- Two caps, one centered at zero and one at π. -/
def cap (s : ℝ) : Profile where
  val y := expNegInvGlue (s * cos y - 1/2)
  smooth := by
    have h : ContDiff ℝ ∞ (fun y => expNegInvGlue (s * cos y - 1/2)) :=
      expNegInvGlue.contDiff.comp (f := fun y => s * cos y - 1/2) (by fun_prop)
    exact Complex.ofRealCLM.contDiff.comp h
  period y := by dsimp only; rw [cos_periodic y]

theorem cap_real (s : ℝ) (p : ℤ) :
    (cap s).coeff (-p) = conj ((cap s).coeff p) :=
  (cap s).real_coeff (by intro x; simp [cap]) p

theorem caps_apart : Apart (cap 1).coeff (cap (-1)).coeff := by
  apply Profile.apart
  intro y hy
  have lt : cos y < 1/2 := by
    by_contra! ge
    exact hy (by simp only [cap]; rw [expNegInvGlue.zero_of_nonpos (by linarith),
      Complex.ofReal_zero])
  filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds lt)] with z hz
  change cos z < 1/2 at hz
  simp only [cap]
  rw [expNegInvGlue.zero_of_nonpos (by linarith),Complex.ofReal_zero]

theorem caps_positive : 0 < ((cap 1).coeff 0 * (cap (-1)).coeff 0).re := by
  have plus : 0 < ((cap 1).coeff 0).re := by
    apply Profile.positive _ (fun _ => expNegInvGlue.nonneg _) (a := 2*π)
      ⟨by positivity,by simp⟩
    exact expNegInvGlue.pos_of_pos (by rw [cos_two_pi]; norm_num)
  have minus : 0 < ((cap (-1)).coeff 0).re := by
    apply Profile.positive _ (fun _ => expNegInvGlue.nonneg _) (a := π)
      ⟨pi_pos,by linarith [pi_pos]⟩
    exact expNegInvGlue.pos_of_pos (by rw [cos_pi]; norm_num)
  have e := congrArg Complex.im (cap_real 1 0)
  simp only [neg_zero,Complex.conj_im] at e
  rw [Complex.mul_re,show ((cap 1).coeff 0).im = 0 by linarith,zero_mul,sub_zero]
  exact mul_pos plus minus

end
end APulso.Slice.CircleData
