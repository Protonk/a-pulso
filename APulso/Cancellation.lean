import APulso.OddPair

/-! The first odd row can cancel at many orders. Its necessary neighbors
use the same polynomials as the two missing rows of OddPair, now based
at zero. The argument of delay is the parameter of the shear. -/

namespace APulso.Agreement
open OddPair Real
open scoped ContDiff
noncomputable section

/-- The ratio of the row at j to the central row when the intervening
orders cancel, in the rotation with the sign of every odd row reversed. -/
def delay : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | j+1 => OddPair.P 0 j

@[simp] theorem delay_zero (t : ℝ) : delay 0 t = 1 := rfl
@[simp] theorem delay_one (t : ℝ) : delay 1 t = 0 := rfl
@[simp] theorem delay_two (t : ℝ) : delay 2 t = 1 := rfl

theorem delay_posExp (j : ℕ) : PosExp (delay j) := by
  cases j with
  | zero => exact .const _ zero_le_one
  | succ j => exact P_posExp 0 j

theorem delay_smooth (j : ℕ) : ContDiff ℝ ∞ (delay j) := by
  suffices ∀ f, PosExp f → ContDiff ℝ ∞ f from this _ (delay_posExp j)
  intro f h
  induction h with
  | const => exact contDiff_const
  | exp => exact contDiff_exp
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

theorem delay_next (j : ℕ) (t : ℝ) :
    delay (j+2) t = delay j t + 4 * exp t *
      (deriv (delay (j+1)) t + ((j:ℝ)+1)^2 * delay (j+1) t) := by
  cases j with
  | zero =>
    have h : delay 1 = fun _ => 0 := rfl
    simp [h]
  | succ j =>
    change OddPair.P 0 (j+2) t = OddPair.P 0 j t + 4 * exp t *
      (deriv (OddPair.P 0 (j+1)) t + ((↑(j+1 : ℕ):ℝ)+1)^2 * OddPair.P 0 (j+1) t)
    rw [OddPair.P]
    simp only [Pi.add_apply, Pi.mul_apply, rate]
    push_cast
    ring

theorem delay_law (j : ℕ) (t : ℝ) :
    HasDerivAt (delay (j+1)) (step t * (delay (j+2) t - delay j t) -
      ((j:ℝ)+1)^2 * delay (j+1) t) t := by
  apply ((delay_posExp _).diff.2 t).congr_deriv
  rw [delay_next, add_sub_cancel_left, step, exp_neg]
  field_simp
  ring

end
end APulso.Agreement
