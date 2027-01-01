import APulso.SpatialSlope
import Mathlib.MeasureTheory.Integral.Prod

/-! Two parallel faces in one period cube. A velocity difference across
each segment joining the faces gives a lower bound on the squared slope. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.TorusSeries Toromi.TorusExtraction Real Set MeasureTheory Filter
noncomputable section

private theorem component_sum (a : State) (j : Fin 3) :
    Summable (fun k => ‖a.val k j‖) :=
  component a.val j (OpeningWeight.sobolev_fourier 0 a.val a.property.1.1
    (lower_order a.property.1.1 (by decide) a.property.2)).1

private theorem dx_eq_gradient (a : State) (i j : Fin 3) (p : Point) :
    dx i (velocity a.val j) p = StrainField.gradient a.val p j i :=
  TorusSeries.derivative i (component_sum a j) (StrainField.grad_absolute a j i) p

/-- Differentiate the Fourier series along y with x and z fixed. -/
private theorem along_y (a : State) (x y z : ℝ) :
    HasDerivAt (fun t => velocity a.val 0 (point x t z))
      (dx 1 (velocity a.val 0) (point x y z)) y := by
  have row (k : Sobolev.Lattice) (t : ℝ) :
      HasDerivAt (fun s => character k (point x s z) * a.val k 0)
        (character k (point x t z) * (symbol 1 k * a.val k 0)) t := by
    have phase : HasDerivAt (fun s => angle k (point x s z)) (vector k 1) t := by
      simpa [angle,point,Fin.sum_univ_three,Matrix.cons_val_two] using
        ((((hasDerivAt_id' t).const_mul (vector k 1)).const_add (vector k 0*x)).add_const
          (vector k 2*z))
    simpa only [character,symbol,mul_assoc] using
      (phase.ofReal_comp.const_mul Complex.I).cexp.mul_const (a.val k 0)
  rw [dx_eq_gradient]
  exact hasDerivAt_tsum (StrainField.grad_absolute a 0 1) row
    (fun k t => by simp only [norm_mul,unit,one_mul,StrainField.grad,le_refl])
    (absolute (component_sum a 0) (point x y z)) y

/-- Integrate (D - Y ‖f'‖)² ≥ 0 on the segment. -/
private theorem face_segment {f f' : ℝ → ℂ} {Y D : ℝ}
    (hy : 0 < Y) (hd : 0 ≤ D) (gap : D ≤ ‖f Y - f 0‖)
    (df : ∀ y, HasDerivAt f (f' y) y) (cf : Continuous f') :
    D^2 ≤ Y * ∫ y in (0:ℝ)..Y, ‖f' y‖^2 := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => df y)
    (cf.intervalIntegrable _ _)] at gap
  have low := gap.trans (intervalIntegral.norm_integral_le_integral_norm hy.le)
  have cap : (∫ y in (0:ℝ)..Y, 2*D*Y * ‖f' y‖) ≤
      ∫ y in (0:ℝ)..Y, D^2 + Y^2 * ‖f' y‖^2 := by
    apply intervalIntegral.integral_mono_on hy.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro y _
    linarith only [sq_nonneg (D - Y * ‖f' y‖)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul] at cap
  apply le_of_mul_le_mul_left _ hy
  linarith only [cap,mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*D*Y)]

/-- Integrate a lower bound on a subinterval and keep the full
period integral on the right. -/
private theorem face_strip {f : ℝ → ℝ} {a b Y C : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*π) (hy : 0 ≤ Y)
    (cf : Continuous f) (nn : ∀ t, 0 ≤ f t)
    (low : ∀ t ∈ Icc a b, C ≤ Y * f t) :
    (b-a)*C ≤ Y * ∫ t in (0:ℝ)..2*π, f t := by
  have cmp := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
    ((cf.const_mul Y).intervalIntegrable _ _) low
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    ha hab hb (Eventually.of_forall nn) (cf.intervalIntegrable _ _)) hy)

/-- Integrate over the rectangle in x and z. At fixed x, swap y
and z to compare each segment with the y integral over a period. -/
private theorem face_box {f : ℝ × ℝ × ℝ → ℝ} (cf : Continuous f) (nn : ∀ p, 0 ≤ f p)
    {x₀ x₁ Y Z D : ℝ} (hx : 0 ≤ x₀) (hxx : x₀ ≤ x₁) (hxl : x₁ ≤ 2*π)
    (hy : 0 < Y) (hyl : Y ≤ 2*π) (hz : 0 ≤ Z) (hzl : Z ≤ 2*π)
    (low : ∀ x ∈ Icc x₀ x₁, ∀ z ∈ Icc 0 Z, D^2 ≤ Y * ∫ y in (0:ℝ)..Y, f (x,y,z)) :
    (x₁-x₀)*Z*D^2 ≤ Y *
      ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, ∫ z in (0:ℝ)..2*π, f (x,y,z) := by
  have pos := hy.le.trans hyl
  rw [mul_assoc (x₁-x₀)]
  refine face_strip hx hxx hxl hy.le (by fun_prop) (fun x =>
    intervalIntegral.integral_nonneg pos fun y _ =>
      intervalIntegral.integral_nonneg pos fun z _ => nn _) ?_
  intro x xmem
  have cont : Continuous (Function.uncurry (fun y z => f (x,y,z))) := by
    unfold Function.uncurry
    fun_prop
  have swap := intervalIntegral_intervalIntegral_swap (F := fun y z => f (x,y,z))
    (a := 0) (b := 2*π) (c := 0) (d := 2*π)
    ((cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  rw [swap, ← sub_zero Z]
  refine face_strip le_rfl hz hzl hy.le (by fun_prop) (fun z =>
    intervalIntegral.integral_nonneg pos fun y _ => nn _) ?_
  intro z zmem
  refine (low x xmem z zmem).trans (mul_le_mul_of_nonneg_left ?_ hy.le)
  exact intervalIntegral.integral_mono_interval le_rfl hy.le hyl
    (Eventually.of_forall fun _ => nn _) (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- If the first velocity component differs by at least D between
the faces y = 0 and y = Y over the whole rectangle, its area times
D² bounds the period integral of the squared gradient from below
after multiplying that integral by the separation Y. -/
theorem face_slope (a : State) {x₀ x₁ Y Z D : ℝ}
    (hx : 0 ≤ x₀) (hxx : x₀ ≤ x₁) (hxl : x₁ ≤ 2*π)
    (hy : 0 < Y) (hyl : Y ≤ 2*π) (hz : 0 ≤ Z) (hzl : Z ≤ 2*π) (hd : 0 ≤ D)
    (gap : ∀ x ∈ Icc x₀ x₁, ∀ z ∈ Icc 0 Z,
      D ≤ ‖velocity a.val 0 (point x Y z) - velocity a.val 0 (point x 0 z)‖) :
    (x₁-x₀)*Z*D^2 ≤ (2*π)^3 * Y * Brocot.slopeSize a := by
  let f (p : ℝ × ℝ × ℝ) :=
    ∑ i, ∑ j, ‖dx i (velocity a.val j) (point p.1 p.2.1 p.2.2)‖^2
  have cont (i j : Fin 3) : Continuous fun p : ℝ × ℝ × ℝ =>
      dx i (velocity a.val j) (point p.1 p.2.1 p.2.2) := by
    simp_rw [dx_eq_gradient]
    apply (StrainField.continuous_gradient a j i).comp
    apply continuous_pi
    intro k
    fin_cases k <;> simp [point,Matrix.cons_val_two] <;> fun_prop
  have cf : Continuous f := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (cont i j).norm.pow 2
  have nn (p) : 0 ≤ f p :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Brocot.slopeSize_eq_spatialSlope, spatialSlope, mul_comm _ Y, mul_assoc Y,
    mul_div_cancel₀ _ (by positivity : (2*π)^3 ≠ 0)]
  refine face_box cf nn hx hxx hxl hy hyl hz hzl ?_
  intro x xmem z zmem
  have c : Continuous fun y => dx 1 (velocity a.val 0) (point x y z) :=
    (cont 1 0).comp (f := fun y => (x,y,z)) (by fun_prop)
  refine (face_segment hy hd (gap x xmem z zmem) (fun y => along_y a x y z) c).trans
    (mul_le_mul_of_nonneg_left ?_ hy.le)
  apply intervalIntegral.integral_mono_on hy.le (c.norm.pow 2 |>.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro y _
  let q (i j : Fin 3) := ‖dx i (velocity a.val j) (point x y z)‖^2
  exact (Finset.single_le_sum (f := q 1) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, q i j)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ 1))

end
end APulso
