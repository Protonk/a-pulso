import APulso.Rapid
import Toromi.TorusPressure
import Toromi.LifetimeProjection
import Toromi.H3Product

/-! Spatial multipliers preserve uniform decay of every time derivative.
The pressure symbol acts on the signed advection before projection. -/

namespace APulso.Rows
open Toromi Toromi.Sobolev Toromi.PeriodicStability
open scoped InnerProductSpace
noncomputable section

variable {I : Set ℝ} {n : ℕ} {u : ℝ → Coeffs}

theorem project (h : Rows I n u) : Rows I n (fun t k => projection k (u t k)) := by
  apply h.map Lifetime.Approximation.projector 0 1 zero_le_one
  intro k x
  rw [pow_zero, one_mul, one_mul]
  exact LocalH3.projection_norm k x

theorem lap (h : Rows I n u) : Rows I n (fun t => PeriodicStability.laplacian (u t)) := by
  apply h.map (fun k => (-(length k)^2 : ℝ) • ContinuousLinearMap.id ℝ CVec) 2 1 zero_le_one
  intro k x
  change ‖(-(length k)^2 : ℝ) • x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _), one_mul]

theorem component (h : Rows I n u) (j : Fin 3) : Rows I n (fun t k => u t k j) := by
  apply h.map (fun _ => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j) 0 1 zero_le_one
  intro k x
  rw [pow_zero, one_mul, one_mul]
  exact PiLp.norm_apply_le x j

private def pressureMap (k : Lattice) : CVec →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => -Complex.I * (inner ℂ (freq k) z / (length k : ℂ)^2)
    map_add' := fun a b => by rw [inner_add_right,add_div,mul_add]
    map_smul' := fun r a => by
      change -Complex.I * (inner ℂ (freq k) ((r:ℂ) • a) / (length k : ℂ)^2) =
        (r:ℂ) * (-Complex.I * (inner ℂ (freq k) a / (length k : ℂ)^2))
      rw [inner_smul_right]
      ring }

/-- One spatial derivative of pressure costs at most the unprojected input. -/
theorem pressure_bound (k : Lattice) (x : CVec) :
    length k * ‖-Complex.I * (inner ℂ (freq k) x / (length k : ℂ)^2)‖ ≤ ‖x‖ := by
  by_cases hk : k = 0
  · simp [hk, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have pos := zero_lt_one.trans_le (frequency_gap hk)
  have key : ‖freq k‖ = length k := by
    simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg pos.le, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos pos)]
  have bound := norm_inner_le_norm (𝕜 := ℂ) (freq k) x
  rw [key] at bound
  exact (mul_le_mul_of_nonneg_left bound pos.le).trans_eq (by ring)

theorem pressure (h : Rows I n u) :
    Rows I n (fun t k => -Complex.I * (inner ℂ (freq k) (u t k) / (length k : ℂ)^2)) := by
  apply h.map pressureMap 0 1 zero_le_one
  intro k x
  change ‖-Complex.I * (inner ℂ (freq k) x / (length k : ℂ)^2)‖ ≤ _
  rw [pow_zero, one_mul, one_mul]
  by_cases hk : k = 0
  · simp [hk, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  exact (le_mul_of_one_le_left (norm_nonneg _) (frequency_gap hk)).trans (pressure_bound k x)

end
end APulso.Rows
