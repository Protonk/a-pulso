import APulso.ResidueSourceCost

/-! When testing one passing row, retain its own sum of squared inputs
in the shorter-key estimate. No sum over other outputs is needed. -/

namespace APulso.ResidueLocal
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot FourierProducts RelaySource Finset Filter
open ResidueSource (Linear pair)
noncomputable section

variable {Q : Lattice → Set Lattice} {k : Lattice} {C M δ β : ℝ}

/-- The selected orders at k need not be closed under reversal. -/
theorem row (x : State) (hk : k ≠ 0) (h : Linear Q C) (hc : 0 ≤ C) :
    d x Q k ^ 2 ≤ (16*C) * (length k * inputSquares x k) := by
  have pos := zero_lt_one.trans_le (frequency_gap hk)
  refine le_of_tendsto ((d_sum x Q k).pow 2) (Eventually.of_forall fun F => ?_)
  have both : (∑ q ∈ F, (pair x (fun _ => 1) q (k-q) + pair x (fun _ => 1) (k-q) q)) ≤
      2 * inputSquares x k := by
    refine le_trans ?_ (ReturnQuota.weighted_sum x k F)
    apply sum_le_sum
    intro q _
    simp only [pair, incomingDecay, profile, pow_one]
    exact le_of_eq (by ring)
  have first := (div_le_iff₀ pos).mp
    (ResidueSource.row x h.weighted hc (fun _ => zero_lt_one) k F)
  exact first.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left both (by positivity : 0 ≤ 8*C)) pos.le).trans_eq (by ring))

/-- A linear set of shorter inputs can supply less than the specified
fraction of a passing row, at the very date of the test. -/
theorem small (x : State) (hk : k ≠ 0) (h : Linear Q C) (hc : 0 ≤ C)
    (hm : 0 ≤ M) (budget : 16*C ≤ (δ*M)^2) (hd : 0 < δ)
    (pass : M * Real.sqrt (length k * inputSquares x k) < β) :
    d x Q k < δ*β := by
  have nn : 0 ≤ length k * inputSquares x k := mul_nonneg (norm_nonneg _) (inputSquares_nn _ _)
  have le : d x Q k ≤ δ*M * Real.sqrt (length k * inputSquares x k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt nn]
    exact (row x hk h hc).trans (mul_le_mul_of_nonneg_right budget nn)
  rw [mul_assoc] at le
  exact le.trans_lt (mul_lt_mul_of_pos_left pass hd)

end
end APulso.ResidueLocal
