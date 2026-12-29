import APulso.ResidueEarlier
import APulso.ResidueLocal
import APulso.ResidueWindow

/-! If M is chosen after the branching requirement, each passing
date pays for its own discarded terms. The earlier bound then holds
at every marked key, with no loss of current share for its history. -/

namespace APulso.ResidueDirect
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayRoots RelayMarks RelayInterval RelayOrders RelayPositive SquarePacking
open RelayMotion (Mask received)
open scoped Classical
noncomputable section
open Brocot ResidueEligible RelaySource
open RelayMotion (interior)

variable {u : ℝ → State} {f : ℝ → Coeffs} {s t θ η M δ : ℝ} {B : Finset ℕ}
  {n depth : ℕ} {k : Lattice}

/-- Bound the heat of the discarded orders by the receipt at that
same output, using only the passing test at that output. -/
theorem discarded (hb : ∀ b ∈ B, 2 ≤ b) (arc : Arc u f s t) (st : s ≤ t)
    (hm : 0 ≤ M) (budget : 16 * ResidueBases.cost B 1 n ≤ (δ*M)^2) (hd : 0 < δ)
    (mem : k ∈ marked u s θ η M depth t) :
    received u (ResidueMask.thin B 1 n (mask u s θ η M depth t)) s t k ≤
      δ * receipt u s θ η M depth t k := by
  have hk : k ≠ 0 := by
    have occ := occupied mem
    rintro rfl
    simp [(u t).property.1.1] at occ
  cases depth with
  | zero =>
    simp [received, RelayKernel.paid, d, RelayMotion.interior, ResidueMask.thin, mask, RelayMarks.receipt]
  | succ j =>
    let P := marked u s θ η M j
    let Q := stage u s θ η M P (RelayRank.cap (length k) - 1)
    let S := mask u s θ η M (j+1) t
    let T := ResidueMask.thin B 1 n S
    have po : OpenDates s t P := marked_open arc hm θ η j
    have qo : OpenDates s t Q := stage_open arc hm po θ η _
    have eq : receipt u s θ η M (j+1) t k = ∫ r in s..t, integrand u s η M P Q k t r :=
      heatReceipt_eq st
    have ia := (RelayMarks.integrable arc po qo η M k ⟨st,le_rfl⟩).intervalIntegrable
      (a := s) (b := t)
    have sel := ResidueMask.selection hb n (ResidueEligible.measurable arc hm θ η (j+1))
    have ib := source_integrable arc st sel.measurable k
    rw [eq, ← intervalIntegral.integral_const_mul, received, RelayKernel.paid]
    apply intervalIntegral.integral_mono_on_of_le_Ioo st
      (ib.continuousOn_mul (RelayKernel.continuous (length k) t).continuousOn)
      (ia.const_mul _)
    intro r hr
    rw [integrand]
    by_cases pass : Passing u η M P Q k t r
    · rw [if_pos ⟨hr,pass⟩, mul_left_comm δ, show Real.exp (-(length k^2) * (t-r)) =
        RelayKernel.weight (length k) t r by unfold RelayKernel.weight; congr 1; ring]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hc := (ResidueBases.cost_pos hb 1 n).le
      exact (ResidueLocal.small (u r) hk
        (sel.closed (fun _ _ => hc) r (Ioo_subset_Icc_self hr)) hc hm budget hd pass.1).le
    have empty : interior T s t r k = ∅ := eq_empty_of_forall_notMem fun _ h =>
      pass h.2.1.2.1
    rw [if_neg (fun h => pass h.2)]
    change _ * d (u r) (interior T s t r) k ≤ _
    simp [d, empty]

/-- The signed estimate at every marked row, including a row used
only once. No lateness condition on s is needed. -/
theorem all_rows (hb : ∀ b ∈ B, 2 ≤ b) (arc : Arc u f s t) (st : s ≤ t)
    (hm : 0 ≤ M) (budget : 16 * ResidueBases.cost B 1 n ≤ (δ*M)^2) (hd : 0 < δ)
    (mem : k ∈ marked u s θ η M depth t) :
    (1-η-δ) * receipt u s θ η M depth t k ≤
      ResidueEarlier.contribution B 1 n u s θ η M depth t k := by
  have cost := discarded hb arc st hm budget hd mem
  have h := ResidueRemainder.bound arc st hm mem
    (ResidueMask.measurable B 1 n (ResidueEligible.measurable arc hm θ η depth))
  unfold ResidueEarlier.contribution ResidueEarlier.survivors
  linarith only [h,cost]

end
end APulso.ResidueDirect
