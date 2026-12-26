import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! At dates T + h sᵢ, invert the Vandermonde matrix of the fixed
offsets and divide coefficient k by h^k. Each such measurement
converges to the corresponding Taylor coefficient at T. -/

namespace APulso.Coalescing
open Filter Set Matrix
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {s : Fin (n+1) → ℝ} {T h : ℝ} {f : ℝ → ℝ}

def dates (s : Fin (n+1) → ℝ) (T h : ℝ) (i : Fin (n+1)) := T + h * s i

theorem positive (s : Fin (n+1) → ℝ) (ht : 0 < T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, 0 < dates s T h i := by
  apply eventually_all.mpr
  intro i
  have lim : Tendsto (fun h => dates s T h i) (𝓝[>] 0) (𝓝 T) := by
    have lh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [dates] using (lh.mul_const (s i)).const_add T
  exact lim.eventually (lt_mem_nhds ht)

def coeff (T : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f T

/-- Coordinates in the monomial basis at the offsets. -/
def weights (s y : Fin (n+1) → ℝ) := (vandermonde s)⁻¹ *ᵥ y

theorem reconstruct (hs : Function.Injective s) (y : Fin (n+1) → ℝ) :
    vandermonde s *ᵥ weights s y = y := by
  rw [weights,mulVec_mulVec,mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hs)),one_mulVec]

theorem weights_polynomial (hs : Function.Injective s) (p : Fin (n+1) → ℝ) :
    weights s (vandermonde s *ᵥ p) = p := by
  rw [weights,mulVec_mulVec,nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hs)),one_mulVec]

private def poly (s : Fin (n+1) → ℝ) (T h : ℝ) (f : ℝ → ℝ) (i : Fin (n+1)) :=
  taylorWithinEval f n (Ioi 0) T (dates s T h i)

private theorem polynomial (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (ht : 0 < T) :
    poly s T h f = vandermonde s *ᵥ fun k => h^k.val * coeff T f k.val := by
  funext i
  rw [poly,taylor_within_apply,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  have reg := hf.contDiffAt (Ioi_mem_nhds ht)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0)
    (contDiffAt_infty.mp reg _) ht]
  simp only [dates,add_sub_cancel_left,smul_eq_mul,vandermonde_apply,coeff,mul_pow]
  ring

private theorem remainder (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (ht : 0 < T)
    (s : Fin (n+1) → ℝ) (i k : Fin (n+1)) :
    Tendsto (fun h => (f (dates s T h i) - poly s T h f i) / h^k.val) (𝓝[>] 0) (𝓝 0) := by
  have small := Real.taylor_tendsto (convex_Ioi 0) (show T ∈ Ioi (0:ℝ) from ht)
    (contDiffOn_infty.mp hf n)
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht)] at small
  have first : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left
    nhdsWithin_le_nhds
  have d : Tendsto (fun h => dates s T h i) (𝓝[>] 0) (𝓝 T) := by
    simpa [dates] using (first.mul_const (s i)).const_add T
  have lim := ((small.comp d).mul_const (s i ^ n)).mul (first.pow (n-k.val))
  rw [zero_mul,zero_mul] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hp
  have h0 : 0 < h := hp
  change ((f (dates s T h i) - poly s T h f i) / (dates s T h i - T)^n) *
    s i ^ n * h ^ (n-k.val) = _
  by_cases hs : s i = 0
  · simp [poly,dates,hs,taylorWithinEval_self]
  rw [show dates s T h i - T = h * s i by simp [dates],mul_pow]
  have pow := pow_mul_pow_sub h (show k.val ≤ n by omega)
  field_simp
  grind

/-- Each coefficient is recovered to its own natural scale, including
when one of the sample dates is T itself. -/
theorem weights_limit (hs : Function.Injective s) (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (ht : 0 < T) (k : Fin (n+1)) :
    Tendsto (fun h => weights s (f ∘ dates s T h) k / h^k.val)
      (𝓝[>] 0) (𝓝 (coeff T f k.val)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  have lim := tendsto_finsetSum Finset.univ fun i _ =>
    (remainder hf ht s i k).const_mul ((vandermonde s)⁻¹ k i)
  simp only [mul_zero,Finset.sum_const_zero] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hp
  have h0 : 0 < h := hp
  have e := congrFun (congrArg (weights s) (polynomial (s := s) (h := h) hf ht)) k
  rw [weights_polynomial hs] at e
  simp only [← mul_div_assoc,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib]
  change (weights s (f ∘ dates s T h) k - weights s (poly s T h f) k) / h^k.val = _
  rw [e,sub_div,mul_div_cancel_left₀ _ (pow_ne_zero _ h0.ne')]

end
end APulso.Coalescing
