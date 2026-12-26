import APulso.DateTaylor
import Mathlib.Topology.Instances.Matrix

/-! A fixed linear observation and n+1 samples of a smooth trace.
After changing the coordinates of the samples the limiting matrix
measures the fixed observation and the Taylor coefficients through n. -/

namespace APulso.Coalescing
open Filter Set Matrix
open scoped Topology ContDiff
noncomputable section

variable {n m : ℕ}

def jet (L : Fin (m+1) → ℝ) (F : Fin (m+1) → ℝ → ℝ) (T : ℝ) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin (m+1) → ℝ) L
    (fun i j => coeff T (F j) i.val))

variable (L : Fin (n+2) → ℝ) (F : Fin (n+2) → ℝ → ℝ)
    (s : Fin (n+1) → ℝ) (T h : ℝ)

/-- Retain the fixed reading and transform the dated ones. -/
def scaled : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n+2) → ℝ) L
    (fun k j => weights s (F j ∘ dates s T h) k / h^k.val))

/-- The same transformation applied to targets h^n y, with first
reading zero. At h = 0 only the highest coefficient survives. -/
def target : Matrix (Fin (n+2)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n+1) → ℝ) 0
    (fun k j => h^(n-k.val) * (vandermonde s)⁻¹ k j))

variable {L F s T h}

theorem scaled_limit (L : Fin (n+2) → ℝ) (hs : Function.Injective s)
    (hf : ∀ j, ContDiffOn ℝ ∞ (F j) (Ioi 0)) (ht : 0 < T) :
    Tendsto (scaled L F s T) (𝓝[>] 0) (𝓝 (jet L F T)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  cases i using Fin.cases with
  | zero => exact tendsto_const_nhds
  | succ k => exact weights_limit hs (hf j) ht k

theorem target_continuous (s : Fin (n+1) → ℝ) : Continuous (target s) := by
  apply continuous_matrix
  intro i j
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ k => exact (continuous_id.pow _).mul continuous_const

theorem target_last (s : Fin (n+1) → ℝ) (y : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    (target s 0 *ᵥ y) k.succ = if k = Fin.last n then weights s y k else 0 := by
  simp only [mulVec,dotProduct,target,of_apply,Fin.cons_succ,mul_assoc,← Finset.mul_sum]
  split
  · subst k
    simp [weights,mulVec,dotProduct]
  rename_i ne
  have lt : k.val < n := Fin.lt_last_iff_ne_last.mpr ne
  rw [zero_pow (by omega : n-k.val ≠ 0),zero_mul]

theorem target_ne (hs : Function.Injective s) : target s 0 ≠ 0 := by
  intro h
  let y : Fin (n+1) → ℝ := fun _ => 1
  have e := target_last s (vandermonde s *ᵥ y) (Fin.last n)
  simp [h,weights_polynomial hs,y] at e

private theorem scaled_apply (x : Fin (n+2) → ℝ) (k : Fin (n+1)) :
    (scaled L F s T h *ᵥ x) k.succ =
      weights s (fun i => ∑ j, F j (dates s T h i) * x j) k / h^k.val := by
  simp only [scaled,of_apply,Fin.cons_succ,weights,mulVec,dotProduct,Function.comp_apply,
    div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private theorem target_apply (y : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    (target s h *ᵥ y) k.succ = h^(n-k.val) * weights s y k := by
  simp only [target,of_apply,Fin.cons_succ,weights,mulVec,dotProduct,mul_assoc,Finset.mul_sum]

theorem scaled_iff (hs : Function.Injective s) (hh : h ≠ 0)
    (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    scaled L F s T h *ᵥ x = target s h *ᵥ y ↔
      (∑ j, L j * x j = 0) ∧ ∀ i, ∑ j, F j (dates s T h i) * x j = h^n * y i := by
  let v (i) := ∑ j, F j (dates s T h i) * x j
  have point (k : Fin (n+1)) :
      (scaled L F s T h *ᵥ x) k.succ = (target s h *ᵥ y) k.succ ↔
      weights s v k = weights s (h^n • y) k := by
    rw [scaled_apply,target_apply,div_eq_iff (pow_ne_zero _ hh),
      mul_comm _ (h^k.val),← mul_assoc,pow_mul_pow_sub h (show k.val ≤ n by omega)]
    simp only [weights,mulVec_smul,Pi.smul_apply,smul_eq_mul,v]
  have first : (scaled L F s T h *ᵥ x) 0 = (target s h *ᵥ y) 0 ↔ ∑ j, L j * x j = 0 := by
    simp [scaled,target,mulVec,dotProduct]
  constructor
  · intro e
    have w : weights s v = weights s (h^n • y) := funext fun k => (point k).mp (congrFun e _)
    have same := congrArg (fun z => vandermonde s *ᵥ z) w
    rw [reconstruct hs,reconstruct hs] at same
    exact ⟨first.mp (congrFun e 0),fun i => congrFun same i⟩
  rintro ⟨kill,hit⟩
  have same : v = h^n • y := funext hit
  funext i
  cases i using Fin.cases with
  | zero => exact first.mpr kill
  | succ k => exact (point k).mpr (by rw [same])

end
end APulso.Coalescing
