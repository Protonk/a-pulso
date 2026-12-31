import APulso.FourierProducts
import APulso.RecipientRate
import Toromi.LifetimeProjection

/-! When every nonlinear output vanishes, the two factors in each
product move by heat at that instant. Sum over the transported rows before
using any cancellation or restriction to two terms. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime.Approximation FourierProducts
noncomputable section

private theorem interaction_sum {a b : Coeffs} (conv : converges a b) (k : Lattice) :
    HasSum (fun q => interaction k q (a (k-q)) (b q)) (bilinear a b k) := by
  have raw := (Equiv.subLeft k).hasSum_iff.mpr (conv k).hasSum
  refine ((projector k).hasSum raw).congr_fun ?_
  intro q
  change factor q (a (k-q)) • projection k (b q) = projection k (advectTerm a b k (k-q))
  rw [advectTerm, sub_sub_cancel]
  change _ = projection k (factor q (a (k-q)) • b q)
  simp only [projection, inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

/-- When all nonlinear outputs vanish, the derivative in `input_deriv` is the sum
of the ordered inputs weighted by the negatives of their heat rates. -/
theorem inputRate_of_inputAt_eq_zero (u : State) (zeroInput : ∀ p, inputAt u p = 0) (k : Lattice) :
    HasSum (fun q => (-incomingDecay k q) • incoming u k q) (inputRate u k) := by
  have heat : vectorField 1 u.val = PeriodicStability.laplacian u.val := by
    funext p
    rw [vectorField, one_smul, ← inputAt, zeroInput, add_zero]
  have reg (s : ℕ) (hs : s ≤ 5) := lower_order u.property.1.1 hs u.property.2
  have lap (s : ℕ) (hs : s ≤ 3) := lower_order
    (by simp [PeriodicStability.laplacian, u.property.1.1]) hs (laplacian_regular u.property.2)
  have left := interaction_sum (convolution_converges (lap 0 (by decide)) (reg 1 (by decide))) k
  have right := interaction_sum (convolution_converges (reg 0 (by decide)) (lap 1 (by decide))) k
  rw [inputRate, heat]
  refine (left.add right).congr_fun fun q => ?_
  simp only [incoming_eq, incomingDecay, neg_add, add_smul, PeriodicStability.laplacian,
    map_smul, smul_apply]

/-- Only the projected ordered terms at this snapshot need vanish
outside the two named rows. No condition is imposed at later dates. -/
theorem inputRate_two (u : State) (zeroInput : ∀ p, inputAt u p = 0) {k i j : Lattice}
    (isolated : ∀ q, q ≠ i → q ≠ j → incoming u k q = 0) :
    inputRate u k = (incomingDecay k j - incomingDecay k i) • incoming u k i := by
  have total : HasSum (incoming u k) 0 := by
    rw [← zeroInput k]
    exact incoming_sum u k
  have shifted := (total.const_smul (incomingDecay k j)).add (inputRate_of_inputAt_eq_zero u zeroInput k)
  rw [smul_zero, zero_add] at shifted
  rw [← shifted.tsum_eq, tsum_eq_single i, sub_eq_add_neg, add_smul]
  intro q hq
  by_cases eq : q = j
  · rw [eq, neg_smul, add_neg_cancel]
  · rw [isolated q hq eq, smul_zero, smul_zero, add_zero]

end
end APulso.Brocot
