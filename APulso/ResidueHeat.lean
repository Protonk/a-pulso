import APulso.ResidueSourceCost

/-! The earlier mask counts shorter inputs per output. Its rows can
change independently at each date, and can be selected afresh for each
receiving date. Only membership of the ordered terms is integrated. -/

namespace APulso.ResidueSource
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot MeasureTheory Set RelaySource
open RelayMotion (Mask interior received bill rate)
noncomputable section

structure Selection (S : Mask) (U : ℝ → ℝ) (s t : ℝ) : Prop where
  measurable : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k}
  fits : ∀ r ∈ Ioo s t, Linear (S r) (U r)

variable {s t : ℝ} {u : ℝ → State} {f : ℝ → Coeffs} {S : Mask} {U : ℝ → ℝ}

theorem Selection.closed (sel : Selection S U s t) (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (r : ℝ) (hr : r ∈ Icc s t) : Linear (interior S s t r) (U r) := by
  intro k R hR P cover
  by_cases hi : r ∈ Ioo s t
  · apply sel.fits r hi k R hR P
    intro p hp
    obtain ⟨le,q,hq,eq⟩ := cover p hp
    exact ⟨le,q,hq.2,eq⟩
  have empty : P = ∅ := Finset.eq_empty_of_forall_notMem (by
    intro p hp
    obtain ⟨_,q,hq,_⟩ := cover p hp
    exact hi hq.1)
  simpa [empty] using mul_nonneg (hu r hr) (zero_le_one.trans hR)

/-- The source-to-heat step works with any integrable upper bound
on the cost of the actual selected orders. -/
theorem transmit (arc : Arc u f s t) (st : s ≤ t)
    (meas : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k})
    {A : ℝ} {a : ℝ → ℝ} (ia : IntervalIntegrable a volume s t)
    (cost : ∀ r ∈ Icc s t, ∀ R : Finset Lattice,
      (∑ k ∈ R, d (u r) (interior S s t r) k ^ 2 / length k) ≤ A * a r) :
    Summable (fun k => length k * received u S s t k ^ 2) ∧
    (∑' k, length k * received u S s t k ^ 2) ≤ A * ∫ r in s..t, a r := by
  have h := RelayKernel.full (D := fun r => d (u r) (interior S s t r)) st (ia.const_mul A)
    (d_measurable (S := interior S s t) arc meas) cost
  rw [intervalIntegral.integral_const_mul] at h
  exact h

/-- The analogue of (63) with a linear count of distinct shorter inputs at each output. -/
theorem heat (arc : Arc u f s t) (st : s ≤ t)
    (sel : Selection S U s t) (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (ia : IntervalIntegrable (rate u U) volume s t) :
    Summable (fun k => length k * received u S s t k ^ 2) ∧
    (∑' k, length k * received u S s t k ^ 2) ≤ 16 * bill u U s t := by
  apply transmit arc st sel.measurable ia
  intro r hr R
  exact ((sel.closed hu r hr).cost (u r) (hu r hr) R).trans_eq (by unfold rate; ring)

end
end APulso.ResidueSource
