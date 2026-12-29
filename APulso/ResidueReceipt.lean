import APulso.ResidueQuadratic
import APulso.ResidueInput

/-! The constraint is local to each output. Different rows can choose
their selections independently and still share one heat estimate. -/

namespace APulso.ResidueReceipt
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayRoots RelayMarks RelayInterval RelayOrders RelayPositive SquarePacking
open RelayMotion (Mask received)
open scoped Classical
noncomputable section
open Brocot MeasureTheory

/-- Use just the orders for k from the selection made for k. -/
def paste (W : Lattice → Mask) : Mask := fun r k => W k r k

/-- At this input every permitted selection supplies less than
the requested fraction of the receipt. -/
def Small (u : ℝ → State) (s t : ℝ) (K : Mask → Prop) (δ : ℝ)
    (J : Lattice → ℝ) (p : Lattice) : Prop :=
  ∀ S, K S → received u S s t p < δ * J p

structure Bound (u : ℝ → State) (s t : ℝ) (K : Mask → Prop) (A : ℝ) : Prop where
  available : ∃ S, K S
  cost : ∀ W, (∀ k, K (W k)) → ∀ I : Finset Lattice,
    (∑ p ∈ I, length p * received u (paste W) s t p ^ 2) ≤ A

variable {u : ℝ → State} {f : ℝ → Coeffs} {U : ℝ → ℝ} {s t : ℝ}

def linear (U : ℝ → ℝ) (s t : ℝ) : Mask → Prop := fun S => ResidueSource.Selection S U s t
def quadratic (U : ℝ → ℝ) (s t : ℝ) : Mask → Prop :=
  fun S => ResidueSource.QuadraticSelection S U s t


theorem linear_bound (arc : Arc u f s t) (st : s ≤ t)
    (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (ia : IntervalIntegrable (RelayMotion.rate u U) volume s t) :
    Bound u s t (linear U s t) (16 * RelayMotion.bill u U s t) := by
  constructor
  · refine ⟨fun _ _ => ∅, fun _ _ => by simp, ?_⟩
    intro r hr k R hR P cover
    have h : P = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨_,q,hq,_⟩ := cover p hp
      exact hq
    simpa [h] using mul_nonneg (hu r (Ioo_subset_Icc_self hr)) (zero_le_one.trans hR)
  intro W hw I
  have sel : ResidueSource.Selection (paste W) U s t :=
    ⟨fun k q => (hw k).measurable k q, fun r hr k => (hw k).fits r hr k⟩
  obtain ⟨summable, cap⟩ := ResidueSource.heat arc st sel hu ia
  exact (summable.sum_le_tsum I (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans cap

theorem quadratic_bound (arc : Arc u f s t) (st : s ≤ t)
    (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (ia : IntervalIntegrable (fun r => U r * X (u r) * slopeSize (u r)) volume s t) :
    Bound u s t (quadratic U s t) (32 * ∫ r in s..t, U r * X (u r) * slopeSize (u r)) := by
  constructor
  · refine ⟨fun _ _ => ∅, fun _ _ => by simp, ?_⟩
    intro r hr k R _ P cover
    have h : P = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨_,q,hq,_⟩ := cover p hp
      exact hq
    simpa [h] using mul_nonneg (hu r (Ioo_subset_Icc_self hr)) (sq_nonneg R)
  intro W hw I
  have sel : ResidueSource.QuadraticSelection (paste W) U s t :=
    ⟨fun k q => (hw k).measurable k q, fun r hr k => (hw k).fits r hr k⟩
  obtain ⟨summable, cap⟩ := ResidueSource.quadratic_heat arc st sel hu ia
  exact (summable.sum_le_tsum I (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans cap

variable {K : Mask → Prop} {A δ θ : ℝ} {J : Lattice → ℝ}

/-- Even with separate witnesses all the inputs share one estimate. -/
theorem Bound.inputs (h : Bound u s t K A) (ht : 0 < θ) (hd : 0 < δ)
    (I : Finset Lattice) (pass : ∀ p ∈ I, θ * ‖(u t).val p‖ ≤ J p)
    (fails : ∀ p ∈ I, ¬Small u s t K δ J p) :
    (δ*θ)^2 * (∑ p ∈ I, length p * ‖(u t).val p‖^2) ≤ A := by
  have choose (p : Lattice) : ∃ S, K S ∧ (p ∈ I → δ * J p ≤ received u S s t p) := by
    by_cases hp : p ∈ I
    · have bad := fails p hp
      unfold Small at bad
      push Not at bad
      obtain ⟨S,sel,large⟩ := bad
      exact ⟨S,sel,fun _ => large⟩
    obtain ⟨S,sel⟩ := h.available
    exact ⟨S,sel,fun hm => (hp hm).elim⟩
  choose W hw large using choose
  refine le_trans ?_ (h.cost W hw I)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [mul_left_comm, ← mul_pow, mul_assoc δ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left (pass p hp) hd.le).trans (large p hp)) 2) (norm_nonneg _)

end
end APulso.ResidueReceipt
