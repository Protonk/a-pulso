import APulso.RelayKernel
import APulso.RelaySource
import APulso.RelayInputs
import APulso.ForcedSlope

/-! Heat receipts along an attained arc, equations (63) and (64).
Each mask specifies actual incoming orders on the original motion.
It may be chosen afresh for each receiving date. -/

namespace APulso.RelayMotion
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open Brocot RelaySource

abbrev Mask := ℝ → Lattice → Set Lattice

/-- No choice at either end of the integration interval is used. -/
def interior (S : Mask) (s t r : ℝ) (k : Lattice) : Set Lattice :=
  {q | r ∈ Ioo s t ∧ q ∈ S r k}

structure Selection (S : Mask) (U : ℝ → ℝ) (s t : ℝ) : Prop where
  measurable : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k}
  fits : ∀ r ∈ Ioo s t, Admissible (S r) (U r)

variable {s t θ α : ℝ} {u : ℝ → State} {f : ℝ → Coeffs}
  {S : Mask} {U : ℝ → ℝ}

theorem one_output (meas : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k})
    (only : ∀ r ∈ Ioo s t, ∀ k j q, q ∈ S r k → q ∈ S r j → k = j) :
    Selection S (fun _ => 1) s t :=
  ⟨meas, fun r hr => RelaySource.one_output _ (only r hr)⟩

theorem Selection.closed (sel : Selection S U s t) (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (r : ℝ) (hr : r ∈ Icc s t) : Admissible (interior S s t r) (U r) := by
  by_cases hi : r ∈ Ioo s t
  · exact fun F hf => sel.fits r hi F (fun e he => (hf e he).2)
  intro F hf
  have empty : F = ∅ := Finset.eq_empty_of_forall_notMem fun e he => hi (hf e he).1
  subst F
  exact ⟨fun _ => 0, fun i v => by simpa using mul_nonneg zero_le_two (hu r hr)⟩

def rate (u : ℝ → State) (U : ℝ → ℝ) (r : ℝ) :=
  U r * energy (u r) * slopeSize (u r)

def bill (u : ℝ → State) (U : ℝ → ℝ) (s t : ℝ) :=
  ∫ r in s..t, rate u U r

def received (u : ℝ → State) (S : Mask) (s t : ℝ) (k : Lattice) :=
  RelayKernel.paid s t (length k) fun r => d (u r) (interior S s t r) k

theorem rate_nn (u : ℝ → State) {r : ℝ} (hu : 0 ≤ U r) : 0 ≤ rate u U r :=
  mul_nonneg (mul_nonneg hu (energy_nn _)) (sq_nonneg _)

theorem bill_nn (u : ℝ → State) (st : s ≤ t) (hu : ∀ r ∈ Icc s t, 0 ≤ U r) :
    0 ≤ bill u U s t :=
  intervalIntegral.integral_nonneg st (fun _ hr => rate_nn _ (hu _ hr))

/-- Equation (63), including summability of the weighted output squares.
It needs neither a fixed mask in time nor finiteness at an output. -/
theorem heat (arc : Arc u f s t) (st : s ≤ t)
    (sel : Selection S U s t) (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (ia : IntervalIntegrable (rate u U) volume s t) :
    Summable (fun k => length k * received u S s t k ^ 2) ∧
    (∑' k, length k * received u S s t k ^ 2) ≤ 36 * bill u U s t := by
  have h := RelayKernel.full (D := fun r => d (u r) (interior S s t r)) st (ia.const_mul 36)
    (d_measurable (S := interior S s t) arc sel.measurable) (by
      intro r hr R
      exact (source_cost (u r) _ (hu r hr) (sel.closed hu r hr) R).trans_eq
        (by unfold rate; ring))
  rw [intervalIntegral.integral_const_mul] at h
  exact h

def total (x : State) (I : Finset Lattice) (w : Lattice → ℝ) : ℝ :=
  ∑ k ∈ I, length k * ‖x.val k‖ * w k

/-- The numerator of (64), with all selected terms charged in absolute
value. Only the signed keys in I contribute to this sum. -/
theorem numerator (arc : Arc u f s t) (st : s ≤ t)
    (sel : Selection S U s t) (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (ia : IntervalIntegrable (rate u U) volume s t) (I : Finset Lattice) :
    total (u t) I (received u S s t) ^ 2 ≤
      (∑ k ∈ I, length k * ‖(u t).val k‖ ^ 2) * (36 * bill u U s t) := by
  obtain ⟨hs,hb⟩ := heat arc st sel hu ia
  have h := (hs.sum_le_tsum I (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))))
  unfold total
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  · exact fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  · intro k _
    exact le_of_eq (by unfold length; ring)

/-- A finite list of actual splits at the receiving date, tested against
the actual receiving rows. Signs within a pair may cancel. -/
def Current (x : State) (I : Finset Lattice) (α : ℝ) : Prop :=
  ∃ (R : Finset Lattice) (P : Lattice → Finset Lattice),
    (∀ k ∈ R, ∀ q ∈ P k, q ∈ I ∧ k-q ∈ I) ∧
    α * RelayRoots.Z x < ∑ k ∈ R, ∑ q ∈ P k,
      length k * SupplyBound.along (x.val k) (incoming x k q)

theorem denominator {x : State} {I : Finset Lattice} {J : Lattice → ℝ}
    (passed : ∀ k ∈ I, θ * ‖x.val k‖ ≤ J k) :
    θ * (∑ k ∈ I, length k * ‖x.val k‖ ^ 2) ≤ total x I J := by
  unfold total
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (passed k hk)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact le_of_eq (by ring)

/-- (64) for any receipts passing the row test on the input set. -/
theorem ratio (arc : Arc u f s t) (st : s ≤ t) (ha : 0 < α) (ht : 0 < θ)
    (sel : Selection S U s t) (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (ia : IntervalIntegrable (rate u U) volume s t) {I : Finset Lattice}
    (large : Current (u t) I α) {J : Lattice → ℝ}
    (passed : ∀ k ∈ I, θ * ‖(u t).val k‖ ≤ J k) :
    0 < total (u t) I J ∧
    total (u t) I (received u S s t) / total (u t) I J ≤
      6 * Real.sqrt 312 / (θ * α) * Real.sqrt (bill u U s t) := by
  obtain ⟨R,P,inside,big⟩ := large
  have mass := RelayInputs.input_mass _ R P I inside ha.le big
  have pos : 0 < ∑ k ∈ I, length k * ‖(u t).val k‖ ^ 2 :=
    pos_of_mul_pos_right ((sq_nonneg α).trans_lt mass) (by norm_num)
  exact ⟨(mul_pos ht pos).trans_le (denominator passed),
    RelayReuse.receipts ha ht mass (bill_nn u st hu) (denominator passed)
      (numerator arc st sel hu ia I)⟩

end
end APulso.RelayMotion
