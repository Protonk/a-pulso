import Toromi.TorusExtraction
import Mathlib.Topology.Order.ProjIcc

/-! Extract a single normalized Fourier coefficient by a bounded map on
continuous functions on a closed period cube. The clamped coordinates
only extend the integrands outside their three integration intervals. -/

namespace APulso.Extract
open Toromi Toromi.Sobolev Toromi.TorusSeries Toromi.TorusExtraction
open Toromi.Interpretation Set Real
noncomputable section
abbrev cube : Set Point := Icc (fun _ => 0) (fun _ => 2 * Real.pi)
instance : CompactSpace ↥cube := by unfold cube; infer_instance

private theorem pos : 0 < 2 * π := by positivity

private def cell (x y z : ℝ) : ↥cube :=
  ⟨point (projIcc _ _ pos.le x) (projIcc _ _ pos.le y) (projIcc _ _ pos.le z), by
    constructor <;> intro i <;> fin_cases i <;>
      first | exact (projIcc _ _ pos.le x).property.1
            | exact (projIcc _ _ pos.le y).property.1
            | exact (projIcc _ _ pos.le z).property.1
            | exact (projIcc _ _ pos.le x).property.2
            | exact (projIcc _ _ pos.le y).property.2
            | exact (projIcc _ _ pos.le z).property.2⟩

private def integrand (k : Lattice) (F : C(↥cube, ℂ)) (x y z : ℝ) : ℂ :=
  F (cell x y z) *
    Complex.exp (-((Interpretation.angle (EndpointConversion.wave k) x y z : ℂ) * Complex.I))

private theorem integrand_cont {X : Type*} [TopologicalSpace X]
    (k : Lattice) (F : C(↥cube, ℂ)) {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous fun s => integrand k F (x s) (y s) (z s) := by
  have c : Continuous fun s => cell (x s) (y s) (z s) := by
    unfold cell
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp [point] <;> fun_prop
  unfold integrand Interpretation.angle
  apply (F.continuous.comp c).mul
  fun_prop

private theorem mean_cont {X : Type*} [TopologicalSpace X] (f : X → ℝ → ℂ)
    (h : Continuous fun x : X × ℝ => f x.1 x.2) : Continuous fun x => mean1 (f x) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := f) (μ := MeasureTheory.volume) h 0 (2 * π)).div_const _

private theorem mean_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    mean1 (fun t => f t + g t) = mean1 f + mean1 g := by
  unfold mean1
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), add_div]

private theorem mean_mul (c : ℂ) (f : ℝ → ℂ) :
    mean1 (fun t => c * f t) = c * mean1 f := by
  unfold mean1
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem mean_bound {f : ℝ → ℂ} {C : ℝ} (h : ∀ r, ‖f r‖ ≤ C) :
    ‖mean1 f‖ ≤ C := by
  have b := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * π) (fun x _ => h x)
  rw [mean1, norm_div, show 2 * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg pos.le, div_le_iff₀ pos]
  simpa [abs_of_pos pos] using b

private theorem middle_cont {X : Type*} [TopologicalSpace X] (k : Lattice)
    (F : C(↥cube, ℂ)) {x y : X → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun r => mean1 (integrand k F (x r) (y r)) :=
  mean_cont _ (integrand_cont k F (hx.comp continuous_fst)
    (hy.comp continuous_fst) continuous_snd)

private theorem outer_cont (k : Lattice) (F : C(↥cube, ℂ)) :
    Continuous fun x => mean1 fun y => mean1 (integrand k F x y) :=
  mean_cont _ (middle_cont k F continuous_fst continuous_snd)

private def sample (k : Lattice) : C(↥cube, ℂ) →ₗ[ℝ] ℂ where
  toFun F := mean1 fun x => mean1 fun y => mean1 (integrand k F x y)
  map_add' F G := by
    have step (x y : ℝ) :
        mean1 (integrand k (F + G) x y) = mean1 (integrand k F x y) + mean1 (integrand k G x y) := by
      have left (P : C(↥cube, ℂ)) : Continuous (integrand k P x y) :=
        integrand_cont k P (continuous_const (y := x)) (continuous_const (y := y)) continuous_id
      rw [← mean_add (left F) (left G)]
      apply congrArg mean1
      funext z
      simp [integrand, add_mul]
    have step' (x : ℝ) :
        (mean1 fun y => mean1 (integrand k (F + G) x y)) =
        (mean1 fun y => mean1 (integrand k F x y)) + mean1 fun y => mean1 (integrand k G x y) := by
      simp_rw [step]
      exact mean_add (middle_cont k F (continuous_const (y := x)) continuous_id)
        (middle_cont k G continuous_const continuous_id)
    simp_rw [step']
    exact mean_add (outer_cont k F) (outer_cont k G)
  map_smul' r F := by
    have e (x y z : ℝ) : integrand k (r • F) x y z = (r : ℂ) * integrand k F x y z := by
      simp [integrand, Complex.real_smul, mul_assoc]
    change (mean1 fun x => mean1 fun y => mean1 fun z => integrand k (r • F) x y z) =
      (r : ℂ) * (mean1 fun x => mean1 fun y => mean1 (integrand k F x y))
    simp_rw [e, mean_mul]

private theorem sample_bound (k : Lattice) (F : C(↥cube, ℂ)) : ‖sample k F‖ ≤ ‖F‖ := by
  change ‖mean1 fun x => mean1 fun y => mean1 (integrand k F x y)‖ ≤ _
  apply mean_bound
  intro x
  apply mean_bound
  intro y
  apply mean_bound
  intro z
  rw [integrand, norm_mul, Complex.norm_exp]
  simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one]
  exact F.norm_coe_le_norm _

def read (k : Lattice) : C(↥cube, ℂ) →L[ℝ] ℂ :=
  (sample k).mkContinuous 1 fun F => by rw [one_mul]; exact sample_bound k F

theorem bound (k : Lattice) (F : C(↥cube, ℂ)) : ‖read k F‖ ≤ ‖F‖ :=
  sample_bound k F

private theorem mean_congr {f g : ℝ → ℂ} (h : ∀ x ∈ Icc 0 (2 * π), f x = g x) :
    mean1 f = mean1 g := by
  unfold mean1
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le pos.le]
  exact fun x hx => h x hx

/-- Extract a coefficient from any translated period cell. The shift acts
by a unit scalar, so no spatial derivative is lost in the readout. -/
theorem shifted {a : Lattice → ℂ} (ha : Summable (fun k => ‖a k‖))
    (k : Lattice) (x : Point) (F : C(↥cube, ℂ))
    (h : ∀ w, F w = series a (x + w.val)) :
    read k F = character k x * a k := by
  let b (p : Lattice) := character p x * a p
  have hb : Summable fun p => ‖b p‖ := by
    simpa only [b,norm_mul,unit,one_mul] using ha
  have same (y : Point) : series a (x+y) = series b y := by
    apply tsum_congr
    intro p
    have add : TorusSeries.angle p (x+y) = TorusSeries.angle p x + TorusSeries.angle p y := by
      simp [TorusSeries.angle, mul_add, Finset.sum_add_distrib]
    dsimp only [b, character]
    rw [add, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  change read k F = b k
  rw [← TorusExtraction.extract b hb k]
  change (mean1 fun s => mean1 fun t => mean1 (integrand k F s t)) = _
  apply mean_congr
  intro s hs
  apply mean_congr
  intro t ht
  apply mean_congr
  intro r hr
  rw [integrand, h, same]
  simp only [cell, projIcc_of_mem pos.le hs, projIcc_of_mem pos.le ht,
    projIcc_of_mem pos.le hr]

end
end APulso.Extract
