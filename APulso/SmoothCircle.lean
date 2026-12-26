import APulso.RightSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smooth periodic profiles in the Fourier convention used by the shear. -/

namespace APulso.Slice.CircleData
open AddCircle MeasureTheory Real Filter
open scoped ContDiff ComplexConjugate
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev RingMap := C(AddCircle (2*π), ℂ)

/-- A smooth function on the transverse circle, presented on its cover. -/
structure Profile where
  val : ℝ → ℂ
  smooth : ContDiff ℝ ∞ val
  period : Function.Periodic val (2*π)

namespace Profile
variable (u : Profile)

def diff : Profile where
  val := deriv u.val
  smooth := ContDiff.deriv' (by simpa using u.smooth)
  period := fun x => by
    rw [← deriv_comp_add_const,show (fun y => u.val (y+2*π)) = u.val from funext u.period]

def circle : RingMap :=
  ⟨liftIoc (2*π) 0 u.val, liftIoc_continuous (u.period 0).symm u.smooth.continuous.continuousOn⟩

def coeff := fourierCoeff u.circle

private theorem coeff_on (p : ℤ) : u.coeff p =
    fourierCoeffOn (show 0 < 0 + 2*π by positivity) u.val p :=
  fourierCoeff_liftIoc_eq _ _

theorem diff_coeff (p : ℤ) :
    u.diff.coeff p = Complex.I * p * u.coeff p := by
  have dp (x : ℝ) : HasDerivAt u.val (u.diff.val x) x :=
    (u.smooth.differentiable (by simp) x).hasDerivAt
  have ci : IntervalIntegrable u.diff.val volume 0 (0+2*π) := u.diff.smooth.continuous.intervalIntegrable 0 (0+2*π)
  rw [coeff_on,coeff_on]
  by_cases h : p = 0
  · subst p
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero,fourier_zero,one_smul,Int.cast_zero,mul_zero,zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dp x) ci,u.period 0,
      sub_self,smul_zero]
  rw [fourierCoeffOn_of_hasDerivAt (show 0 < 0 + 2*π by positivity) h (fun x _ => dp x) ci,
    u.period 0,sub_self,mul_zero]
  push_cast
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast h
  have hp' : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring

def step : ℕ → Profile
  | 0 => u
  | n+1 => (step n).diff

theorem step_coeff (n : ℕ) (p : ℤ) :
    (u.step n).coeff p = (Complex.I * (p:ℂ))^n * u.coeff p := by
  induction n with
  | zero => simp [step]
  | succ n ih => rw [step,diff_coeff,ih,pow_succ' _ n]; ring

theorem step_val (n : ℕ) : (u.step n).val = iteratedDeriv n u.val := by
  induction n with
  | zero => simp [step]
  | succ n ih => rw [step,diff,iteratedDeriv_succ]; exact congrArg deriv ih

theorem coeff_bound (v : RingMap) (p : ℤ) : ‖fourierCoeff v p‖ ≤ ‖v‖ := by
  have h (x : AddCircle (2*π)) : ‖fourier (-p) x • v x‖ ≤ ‖v‖ := by
    rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
    exact v.norm_coe_le_norm _
  simpa [fourierCoeff] using norm_integral_le_of_norm_le_const
    (μ := haarAddCircle) (ae_of_all _ h)

theorem rapid : Rapid u.coeff := by
  intro n
  let B := ‖(u.step (n+2)).circle‖
  apply Summable.of_norm_bounded_eventually
    ((summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left (2^n * B))
  filter_upwards [show ∀ᶠ p : ℤ in cofinite, p ≠ 0 from (Set.finite_singleton (0:ℤ)).compl_mem_cofinite]
    with p hp
  have ge : 1 ≤ |(p:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |p| by have := abs_pos.mpr hp; omega)
  have cap : |(p:ℝ)|^(n+2) * ‖u.coeff p‖ ≤ B := by
    have h : ‖(u.step (n+2)).coeff p‖ ≤ B := coeff_bound _ _
    rwa [step_coeff,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
      ← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] at h
  rw [Real.norm_of_nonneg (by positivity),← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity),← sq_abs]
  calc
    _ ≤ ‖u.coeff p‖ * (2 * |(p:ℝ)|)^n * |(p:ℝ)|^2 := by gcongr; linarith
    _ = 2^n * (|(p:ℝ)|^(n+2) * ‖u.coeff p‖) := by rw [mul_pow,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cap (by positivity)

end Profile
end
end APulso.Slice.CircleData
