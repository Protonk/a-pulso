import APulso.FramePrimitive
import Toromi.TorusSeries

/-! Identify the moving input in the ordinary (unweighted) Fourier
coefficients and on the physical periodic cover. -/

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.GlobalControl
noncomputable section

/-- The same force sampled at x + L t² e. -/
def moving (e : Point) (L : ℝ) (g : ℝ → State) (t : ℝ) : State :=
  Primitive.decode (drive e (fun s => Primitive.encode (g s)) L t)

theorem moving_mode (e : Point) (L : ℝ) (g : ℝ → State) (t : ℝ) (k : Lattice) :
    (moving e L g t).val k =
      Complex.exp (Complex.I * (L * t^2 * rate e k : ℝ)) • (g t).val k := by
  change (length k ^ 5)⁻¹ • (drive e (fun s => Primitive.encode (g s)) L t).val k = _
  unfold drive
  rw [shift_mode, smul_comm]
  exact congrArg _ (Primitive.read_encode (g t) k)

/-- In particular the force budget based on instantaneous magnitudes
has exactly the same value before and after translation. -/
theorem moving_size (e : Point) (L : ℝ) (g : ℝ → State) (t : ℝ) :
    minusOne (moving e L g t).val = minusOne (g t).val := by
  unfold minusOne
  apply tsum_congr
  intro k
  simp only [negativeRow, moving_mode, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]

theorem moving_velocity (e : Point) (L : ℝ) (g : ℝ → State) (t : ℝ) (j : Fin 3) (x : Point) :
    velocity (moving e L g t).val j x = velocity (g t).val j (x + (L*t^2) • e) := by
  apply tsum_congr
  intro k
  have angle_add : angle k (x + (L*t^2) • e) = angle k x + L*t^2 * rate e k := by
    simp only [angle, rate, H5Translation.coordinate, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [character, angle_add, Complex.ofReal_add, mul_add, Complex.exp_add,
    moving_mode, PiLp.smul_apply, smul_eq_mul, mul_assoc]

end
end APulso.Frame
