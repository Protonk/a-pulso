import APulso.Heat
import Toromi.LifetimeComparisonApproximation

/-! Residual estimates in the finite partial sums used by Toromi.
This avoids extra summability hypotheses on intermediate differences. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability
noncomputable section

def NegativeBound (f : Coeffs) (C : ℝ) : Prop :=
  ∀ S : Finset Lattice, ∑ k ∈ S, negativeRow f k ≤ C

namespace NegativeBound
variable {f g : Coeffs} {C D : ℝ}

theorem of_sum (s : Summable (negativeRow f)) (le : minusOne f ≤ C) :
    NegativeBound f C :=
  fun S => (s.sum_le_tsum S (fun k _ => negativeRow_nonneg _ k)).trans le

theorem state (a : State) : NegativeBound a.val (minusOne a.val) :=
  of_sum (summable_masses a.property.1.1
    (lower_order a.property.1.1 (by decide : 3 ≤ 5) a.property.2)).1 le_rfl

theorem mono (h : NegativeBound f C) (le : C ≤ D) : NegativeBound f D :=
  fun S => (h S).trans le

theorem neg (h : NegativeBound f C) : NegativeBound (-f) C := by
  intro S
  simpa only [negativeRow, Pi.neg_apply, norm_neg] using h S

theorem add (h : NegativeBound f C) (j : NegativeBound g D) : NegativeBound (f+g) (C+D) := by
  intro S
  have e (k : Lattice) : negativeRow (f+g) k ≤ negativeRow f k + negativeRow g k := by
    simp only [negativeRow, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (inv_nonneg.mpr (norm_nonneg _))
  refine (Finset.sum_le_sum (fun k _ => e k)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (h S) (j S)

theorem sub (h : NegativeBound f C) (j : NegativeBound g D) : NegativeBound (f-g) (C+D) := by
  rw [sub_eq_add_neg]; exact h.add j.neg

theorem smul (h : NegativeBound f C) (r : ℝ) : NegativeBound (r • f) (|r| * C) := by
  intro S
  have e (k : Lattice) : negativeRow (r • f) k = |r| * negativeRow f k := by
    rw [negativeRow, negativeRow, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_left_comm]
  simp_rw [e, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h S) (abs_nonneg _)

theorem contract (h : NegativeBound f C) {r : ℝ} (hr : |r| ≤ 1) :
    NegativeBound (r • f) C :=
  (h.smul r).mono (mul_le_of_le_one_left (by simpa using h ∅) hr)

theorem total (h : NegativeBound f C) :
    minusOne f ≤ C :=
  le_of_tendsto (summable_of_sum_le (negativeRow_nonneg f) h).hasSum
    (Filter.Eventually.of_forall h)

end NegativeBound
end
end APulso
