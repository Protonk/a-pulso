import APulso.PhysicalRun

/-! Transfer a periodic solution in laboratory coordinates to the paper's
units without changing its clock. The laboratory period is one and the
viscosity is (2π)⁻². The PDE is required only at interior times. -/

namespace APulso.UnitPeriod
open Toromi Toromi.TorusSeries Set Real
open scoped ContDiff
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Field := ℝ × Space → Space
abbrev Scalar := ℝ × Space → ℝ

def c : ℝ := 2 * π
theorem c_pos : 0 < c := by unfold c; positivity

def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- Return from a point on the paper's cover to the unit-period cover. -/
def lab : Point →L[ℝ] Space :=
  c⁻¹ • (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap

theorem lab_apply (x : Point) (j : Fin 3) : lab x j = c⁻¹ * x j := rfl

theorem lab_line (x : Point) (i : Fin 3) (r : ℝ) :
    lab (line x i r) = lab x + (c⁻¹*r) • axis i := by
  ext j
  simp [lab_apply,line,axis,mul_add,mul_ite]

theorem lab_period (x : Point) (i : Fin 3) :
    lab (line x i (2 * π)) = lab x + axis i := by
  rw [lab_line,← show c = 2 * π from rfl,inv_mul_cancel₀ c_pos.ne',one_smul]

def lift (U : Field) (t : ℝ) (j : Fin 3) (x : Point) : ℂ :=
  ((c * U (t,lab x) j : ℝ) : ℂ)

def pressure (P : Scalar) (t : ℝ) (x : Point) : ℂ :=
  ((c^2 * P (t,lab x) : ℝ) : ℂ)

def spatial (U : Field) (t : ℝ) (x : Space) := fderiv ℝ (fun y => U (t,y)) x

def divergence (U : Field) (t : ℝ) (x : Space) :=
  ∑ i, spatial U t x (axis i) i

/-- Laboratory momentum with viscosity ν. Advection uses the spatial
derivative in the direction of the actual velocity. -/
def residual (ν : ℝ) (U : Field) (P : Scalar) (t : ℝ) (x : Space) : Space :=
  fderiv ℝ (fun r => U (r,x)) t 1 + spatial U t x (U (t,x)) -
    ν • ∑ i, fderiv ℝ (fun y => spatial U t y (axis i)) x (axis i) +
    ∑ i, fderiv ℝ (fun y => P (t,y)) x (axis i) • axis i

variable {U F : Field} {P : Scalar} {s T t : ℝ} {I : Set ℝ}

private def coord (i : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

theorem lift_smooth (h : ContDiffOn ℝ ∞ U (I ×ˢ univ)) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => lift U z.1 j z.2) (I ×ˢ univ) := by
  have curve : ContDiff ℝ ∞ (fun z : ℝ × Point => (z.1, lab z.2)) :=
    contDiff_fst.prodMk (lab.contDiff.comp contDiff_snd)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul
    ((coord j).contDiff.comp_contDiffOn
      (h.comp curve.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩))))

theorem pressure_smooth (h : ContDiffOn ℝ ∞ P (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => pressure P z.1 z.2) (I ×ˢ univ) := by
  have curve : ContDiff ℝ ∞ (fun z : ℝ × Point => (z.1, lab z.2)) :=
    contDiff_fst.prodMk (lab.contDiff.comp contDiff_snd)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul
    (h.comp curve.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)))

private theorem slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ × Space → E} (h : ContDiffOn ℝ ∞ W (I ×ˢ univ)) (ht : t ∈ I) :
    ContDiff ℝ ∞ (fun x => W (t,x)) :=
  contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨ht,mem_univ _⟩))

private theorem along (x : Point) (i : Fin 3) :
    HasDerivAt (fun s => lab (line x i s)) (c⁻¹ • axis i) 0 := by
  simp_rw [lab_line]
  simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul c⁻¹).smul_const (axis i)).const_add (lab x))

private theorem derivative {W : Space → Space} (h : ContDiff ℝ ∞ W)
    (x : Point) (i j : Fin 3) (a : ℝ) :
    dx i (fun y => ((a * W (lab y) j : ℝ) : ℂ)) x =
      ((a * (c⁻¹ * fderiv ℝ W (lab x) (axis i) j) : ℝ) : ℂ) := by
  have d := (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (along x i)
  have z : line x i 0 = x := by funext l; simp [line]
  have e := (((coord j).hasFDerivAt.comp_hasDerivAt _ d).const_mul a).ofReal_comp.deriv
  rw [z,map_smul,map_smul] at e
  exact e

theorem lift_dx (h : ContDiff ℝ ∞ (fun y => U (t,y))) (i j : Fin 3) (x : Point) :
    dx i (lift U t j) x = (spatial U t (lab x) (axis i) j : ℂ) := by
  have d := derivative h x i j c
  rw [mul_inv_cancel_left₀ c_pos.ne'] at d
  exact d

theorem lift_divergence (h : ContDiffOn ℝ ∞ U (I ×ˢ univ))
    (div : ∀ t ∈ I, ∀ x, divergence U t x = 0) (ht : t ∈ I) (x : Point) :
    ∑ i, dx i (lift U t i) x = 0 := by
  simp_rw [lift_dx (U := U) (t := t) (slice h ht)]
  rw [← Complex.ofReal_sum,← divergence,div t ht,Complex.ofReal_zero]

private theorem second (h : ContDiff ℝ ∞ (fun y => U (t,y))) (i j : Fin 3) (x : Point) :
    dx i (dx i (lift U t j)) x =
      ((c⁻¹ * fderiv ℝ (fun y => spatial U t y (axis i)) (lab x) (axis i) j : ℝ) : ℂ) := by
  have d : ContDiff ℝ ∞ (fun y => spatial U t y (axis i)) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  rw [funext (lift_dx h i j)]
  simpa only [one_mul] using derivative d x i j 1

private theorem pressure_dx (h : ContDiff ℝ ∞ (fun y => P (t,y))) (j : Fin 3) (x : Point) :
    dx j (pressure P t) x =
      ((c * fderiv ℝ (fun y => P (t,y)) (lab x) (axis j) : ℝ) : ℂ) := by
  have d := (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (along x j)
  have z : line x j 0 = x := by funext l; simp [line]
  have e := (d.const_mul (c^2)).ofReal_comp.deriv
  rw [z,map_smul,smul_eq_mul,← mul_assoc,show c^2*c⁻¹ = c by
    rw [sq,mul_assoc,mul_inv_cancel₀ c_pos.ne',mul_one]] at e
  exact e

private theorem vecSum (v : Fin 3 → Space) (j : Fin 3) :
    (∑ i, v i) j = ∑ i, v i j := map_sum (coord j) v Finset.univ

private theorem advect (A : Space →L[ℝ] Space) (v : Space) (j : Fin 3) :
    A v j = ∑ i, v i * A (axis i) j := by
  have eq : (∑ i, v i • axis i) = v := by
    ext i
    simp [vecSum,axis,mul_ite]
  conv_lhs => arg 1; rw [← eq]
  rw [map_sum,vecSum]
  simp

private theorem rescale (hu : ContDiff ℝ ∞ (fun y => U (t,y)))
    (hp : ContDiff ℝ ∞ (fun y => P (t,y)))
    (eq : ∀ x, residual (c⁻¹ ^ 2) U P t x = F (t,x)) (j : Fin 3) (x : Point) :
    ((c * fderiv ℝ (fun r => U (r,lab x)) t 1 j : ℝ) : ℂ) =
      (∑ i, dx i (dx i (lift U t j)) x) -
      (∑ i, lift U t i x * dx i (lift U t j) x) -
      dx j (pressure P t) x + lift F t j x := by
  have grad (A : Space →L[ℝ] ℝ) : (∑ i, A (axis i) • axis i) j = A (axis j) := by
    simp [vecSum,axis,mul_ite]
  simp_rw [second hu, lift_dx hu, pressure_dx hp]
  simp only [lift,← eq,residual,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
    smul_eq_mul,grad,vecSum,advect (spatial U t (lab x)) (U (t,lab x))]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    ← Complex.ofReal_add, Complex.ofReal_inj,mul_assoc, ← Finset.mul_sum]
  have cancel : c * c⁻¹ ^ 2 = c⁻¹ := by rw [sq, mul_inv_cancel_left₀ c_pos.ne']
  linear_combination (∑ i, fderiv ℝ (fun y => spatial U t y (axis i)) (lab x) (axis i) j) * cancel

/-- Choosing ν = c⁻² leaves the time variable unchanged. -/
theorem momentum (hu : ContDiffOn ℝ ∞ U (Ico s T ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ P (Ico s T ×ˢ univ))
    (eq : ∀ t ∈ Ioo s T, ∀ x, residual (c⁻¹ ^ 2) U P t x = F (t,x)) :
    Momentum (lift U) (pressure P) (lift F) s T := by
  intro t ht j x
  have mem : t ∈ Ico s T := Ioo_subset_Ico_self ht
  have smooth : ContDiffOn ℝ ∞ (fun r => U (r,lab x)) (Ico s T) :=
    hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => ⟨hr,mem_univ _⟩)
  have d := ((smooth.contDiffAt (Ico_mem_nhds ht.1 ht.2)).differentiableAt
    (by simp)).hasFDerivAt.hasDerivAt
  exact (((coord j).hasFDerivAt.comp_hasDerivAt t d).const_mul c).ofReal_comp.congr_deriv
    (rescale (slice hu mem) (slice hp mem) (eq t ht) j x)

theorem lift_high (high : ∀ B : ℝ, ∃ t ∈ Ico s T, ∃ y, B < ‖U (t,y)‖) :
    ∀ B : ℝ, ∃ t ∈ Ico s T, ∃ x : Point, B < ‖WithLp.toLp 2 (fun j => lift U t j x)‖ := by
  intro B
  obtain ⟨t,ht,y,h⟩ := high (B / c)
  let x : Point := fun j => c * y j
  have eq : lab x = y := by ext j; exact inv_mul_cancel_left₀ c_pos.ne' (y j)
  refine ⟨t,ht,x,?_⟩
  have norm : ‖WithLp.toLp 2 (fun j => lift U t j x)‖ = ‖c • U (t,y)‖ := by
    simp [EuclideanSpace.norm_eq,lift,eq]
  rw [norm,norm_smul,Real.norm_of_nonneg c_pos.le,mul_comm]
  exact (div_lt_iff₀ c_pos).mp h

end
end APulso.UnitPeriod
