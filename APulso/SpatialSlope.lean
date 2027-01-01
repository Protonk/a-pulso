import APulso.BrocotMixed
import Toromi.StrainGeometry
import Toromi.TorusParseval

/-! The squared slope in physical coordinates. Apply Parseval to each
directional derivative, keeping all three velocity components together.
The period cube has side 2π, so the derivative multiplier at k is i kᵢ. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.TorusSeries Toromi.TorusExtraction Toromi.TorusParseval Real
noncomputable section

/-- Mean of the squared gradient over the period cube. -/
def spatialSlope (V : Fin 3 → Point → ℂ) : ℝ :=
  (∫ x in (0 : ℝ)..2*π, ∫ y in (0 : ℝ)..2*π, ∫ z in (0 : ℝ)..2*π,
    ∑ i, ∑ j, ‖dx i (V j) (point x y z)‖ ^ 2) / (2*π)^3

private def partialRows (a : State) (i : Fin 3) : Coeffs :=
  fun k => symbol i k • a.val k

private theorem partial_le (a : State) (i : Fin 3) (k : Lattice) :
    ‖partialRows a i k‖ ≤ profile 1 a.val k := by
  simp only [partialRows,norm_smul,symbol,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,profile,pow_one]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (vector k) i) (norm_nonneg _)

private theorem summable_profile (a : State) (n : ℕ) (b : n+2 ≤ 5) :
    Summable (profile n a.val) :=
  (OpeningWeight.sobolev_fourier n a.val a.property.1.1
    (lower_order a.property.1.1 b a.property.2)).1

private theorem partial_eq (a : State) (i j : Fin 3) :
    dx i (velocity a.val j) = velocity (partialRows a i) j :=
  funext (velocity_partial a.val i j (summable_profile a 0 (by decide))
    (summable_profile a 1 (by decide)))

private theorem partial_parseval (a : State) (i : Fin 3) :
    spatialSquare (fun j => dx i (velocity a.val j)) = ∑' k, ‖partialRows a i k‖^2 := by
  have real (k) : partialRows a i (-k) = conjVec (partialRows a i k) := by
    ext j
    exact StrainField.grad_conj a k j i
  have sm : Summable (profile 0 (partialRows a i)) := by
    unfold profile
    simp only [pow_zero,one_mul]
    exact .of_nonneg_of_le (fun _ => norm_nonneg _) (partial_le a i)
      (summable_profile a 1 (by decide))
  rw [funext (partial_eq a i),parseval _ real sm,FixedReceiver.l2,totalSize,
    Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]

/-- The three coordinate derivatives partition the Fourier weight |k|². -/
theorem Brocot.slopeSize_eq_spatialSquare (a : State) :
    Brocot.slopeSize a = ∑ i, spatialSquare (fun j => dx i (velocity a.val j)) := by
  have sum (i) : Summable (fun k => ‖partialRows a i k‖^2) :=
    .of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => pow_le_pow_left₀ (norm_nonneg _) (partial_le a i k) 2)
      (Brocot.squares a 1 (by decide)).summable
  simp_rw [partial_parseval]
  rw [← Summable.tsum_finsetSum (fun i _ => sum i),Brocot.slopeSize,
    ← (Brocot.squares a 1 (by decide)).tsum_eq]
  apply tsum_congr
  intro k
  simp only [partialRows,norm_smul,symbol,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    profile,pow_one,mul_pow,← Finset.sum_mul,length,EuclideanSpace.norm_sq_eq]

private theorem cube_square (V : Fin 3 → Point → ℂ) :
    spatialSquare V = (∫ x in (0 : ℝ)..2*π, ∫ y in (0 : ℝ)..2*π,
      ∫ z in (0 : ℝ)..2*π, ∑ j, ‖V j (point x y z)‖^2) / (2*π)^3 := by
  have mean (g : ℝ → ℝ) : Interpretation.mean1 (fun t => (g t : ℂ)) =
      (((∫ x in (0 : ℝ)..2*π, g x) / (2*π) : ℝ) : ℂ) := by
    rw [Interpretation.mean1,intervalIntegral.integral_ofReal]
    push_cast
    rfl
  simp only [spatialSquare,Interpretation.fourierCoeff,Interpretation.angle,
    EndpointConversion.wave,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_mul,add_zero,
    Complex.ofReal_zero,neg_zero,Complex.exp_zero,mul_one,mean,Complex.ofReal_re,
    intervalIntegral.integral_div]
  ring

private theorem sum_integral (f : Fin 3 → Point → ℝ) (cf : ∀ i, Continuous (f i)) :
    (∫ x in (0 : ℝ)..2*π, ∫ y in (0 : ℝ)..2*π, ∫ z in (0 : ℝ)..2*π,
      ∑ i, f i (point x y z)) =
      ∑ i, ∫ x in (0 : ℝ)..2*π, ∫ y in (0 : ℝ)..2*π,
        ∫ z in (0 : ℝ)..2*π, f i (point x y z) := by
  let F (i : Fin 3) (p : ℝ × ℝ × ℝ) := f i (point p.1 p.2.1 p.2.2)
  have cont (i : Fin 3) : Continuous (F i) := by
    apply (cf i).comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp [point,Matrix.cons_val_two] <;> fun_prop
  have sum (g : Fin 3 → ℝ → ℝ) (cg : ∀ i, Continuous (g i)) :
      (∫ x in (0 : ℝ)..2*π, ∑ i, g i x) = ∑ i, ∫ x in (0 : ℝ)..2*π, g i x :=
    intervalIntegral.integral_finsetSum fun i _ => (cg i).intervalIntegrable _ _
  change (∫ x in (0 : ℝ)..2*π, ∫ y in (0 : ℝ)..2*π, ∫ z in (0 : ℝ)..2*π,
    ∑ i, F i (x,y,z)) = _
  simp_rw [fun x y => sum (fun i z => F i (x,y,z)) (fun i => by fun_prop),
    fun x => sum (fun i y => ∫ z in (0 : ℝ)..2*π, F i (x,y,z)) (fun i => by fun_prop)]
  exact sum (fun i x => ∫ y in (0 : ℝ)..2*π, ∫ z in (0 : ℝ)..2*π, F i (x,y,z))
    (fun i => by fun_prop)

/-- Parseval for the squared homogeneous H¹ seminorm of any state.
The state regularity already suffices to differentiate the series. -/
theorem Brocot.slopeSize_eq_spatialSlope (a : State) :
    Brocot.slopeSize a = spatialSlope (velocity a.val) := by
  have cont (i : Fin 3) : Continuous fun x => ∑ j, ‖dx i (velocity a.val j) x‖^2 := by
    refine continuous_finsetSum _ fun j _ => Continuous.pow (Continuous.norm ?_) _
    rw [partial_eq]
    exact StrainField.continuous_gradient a j i
  rw [Brocot.slopeSize_eq_spatialSquare,spatialSlope,
    sum_integral (fun i x => ∑ j, ‖dx i (velocity a.val j) x‖^2) cont,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => cube_square _

end
end APulso
