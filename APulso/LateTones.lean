import APulso.WhichWay
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix

/-! A finite set of transverse tones and the matrix obtained from their
first interaction. The row at time zero will enforce exact cancellation
of the leading amplitude. -/

namespace APulso.Slice.Late
open Matrix Filter Real
open scoped Topology ComplexConjugate
noncomputable section

variable {n : ℕ}

/-- The cosine primitive with Fourier coefficients one at the indicated
positive frequencies and their negatives. We launch its derivative. -/
def tones (lo hi : ℕ) (j : ℤ) : ℂ :=
  if lo ≤ j.natAbs ∧ j.natAbs ≤ hi then 1 else 0

theorem rapid (lo hi : ℕ) : Rapid (tones lo hi) := by
  intro d
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(hi:ℤ)) hi)
  intro j hj
  rw [Finset.mem_Icc] at hj
  have h : ¬ j.natAbs ≤ hi := by omega
  simp [tones,h]

theorem band (lo hi : ℕ) : Band (grad (tones lo hi)) := by
  apply Band.gradient (rapid _ _)
  intro j
  simp [tones,apply_ite (conj)]

def freq (i : Fin n) := i.val + 1

theorem overlap_tone (i : Fin n) (t : ℝ) :
    (overlap (tones 1 n) (tones (freq i) (freq i)) t).re / 2 =
      exp (-(2*(freq i:ℝ)^2)*t) := by
  let p := (freq i : ℤ)
  have hp : p ≠ -p := by unfold p freq; omega
  have ht : tones 1 n p = 1 := by simp [p,tones,freq]; omega
  have hs : tones (freq i) (freq i) p = 1 := by simp [p,tones]
  have flip (a b : ℕ) (j : ℤ) : tones a b (-j) = tones a b j := by simp [tones]
  unfold overlap
  rw [tsum_eq_sum (s := {p,-p})]
  · rw [Finset.sum_pair hp]
    simp only [ht,hs,flip,mul_one,damp,p,Int.cast_neg,neg_sq,Complex.add_re,
      Complex.ofReal_re,Int.cast_natCast]
    ring
  intro j h
  have off : ¬(freq i ≤ (-j).natAbs ∧ (-j).natAbs ≤ freq i) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,p] at h
    omega
  rw [show tones (freq i) (freq i) (-j) = 0 from if_neg off,mul_zero,mul_zero]

theorem distinct {T : ℝ} (pos : 0 < T) :
    Function.Injective (fun i : Fin n => exp (-(2*(freq i:ℝ)^2)*T)) := by
  intro i j eq
  have sq := mul_right_cancel₀ pos.ne' (exp_injective eq)
  have h : (freq i:ℝ)^2 = (freq j:ℝ)^2 := by linarith
  have e : freq i ^ 2 = freq j ^ 2 := by exact_mod_cast h
  unfold freq at e
  exact Fin.ext (by nlinarith)

/-- Each exact column may have arbitrary higher order corrections.
One sufficiently small scale works simultaneously for every target. -/
theorem interpolate {T : ℝ} (pos : 0 < T) (entry : ℝ → Fin n → Fin n → ℝ)
    (col : ∀ i j, Tendsto (fun r => entry r i j) (𝓝[>] 0)
      (𝓝 (exp (-(2*(freq j:ℝ)^2)*(i.val*T))))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y : Fin n → ℝ, ∃ b : Fin n → ℝ,
      ∀ i, ∑ j, entry r i j * b j = y i := by
  let A (r : ℝ) := Matrix.of (entry r)
  let V := (vandermonde (fun i : Fin n => exp (-(2*(freq i:ℝ)^2)*T)))ᵀ
  have lim : Tendsto A (𝓝[>] 0) (𝓝 V) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [A,V,of_apply,transpose_apply,vandermonde_apply,← exp_nat_mul]
    convert col i j using 2
    ring_nf
  have nz : V.det ≠ 0 := by
    unfold V
    rw [det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr (distinct pos)
  have det : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) :=
    continuous_id.matrix_det
  filter_upwards [((det.tendsto V).comp lim).eventually_ne nz] with r hr y
  refine ⟨(A r).det⁻¹ • (A r).cramer y,?_⟩
  have eq : A r *ᵥ ((A r).det⁻¹ • (A r).cramer y) = y := by
    rw [mulVec_smul,mulVec_cramer,inv_smul_smul₀ (show (A r).det ≠ 0 from hr)]
  exact fun i => congrFun eq i

end
end APulso.Slice.Late
