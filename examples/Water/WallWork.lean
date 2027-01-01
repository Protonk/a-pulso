import Water.Wall

/-!
# Comparing two histories at the outlet

At the sample dates the head is the sealed level minus the response to
discharge. The two runs use the same linear response and the same
nondecreasing law. The signed work estimate for the response is an
input, derived for the strip in the lab edition at 30e34ed, examples/freeboard/signed-work.md.
-/

namespace Water.WallWork
open Finset

variable {ι : Type*} [Fintype ι] {K : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {f : ℝ → ℝ} {S S' q q' : ι → ℝ}

/-- A signed difference of outward discharges tests the response at
every date, including those at which just one outlet is open. -/
theorem compare (hf : Monotone f)
    (left : ∀ i, q i = f (S i - K q i)) (right : ∀ i, q' i = f (S' i - K q' i)) :
    ∑ i, (q - q') i * K (q - q') i ≤ ∑ i, (q - q') i * (S - S') i := by
  rw [map_sub]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  rcases le_total (S i - K q i) (S' i - K q' i) with h | h
  · exact mul_le_mul_of_nonpos_left (by linarith)
      (sub_nonpos.mpr ((left i).le.trans ((hf h).trans (right i).ge)))
  · exact mul_le_mul_of_nonneg_left (by linarith)
      (sub_nonneg.mpr ((right i).le.trans ((hf h).trans (left i).ge)))

/-- The strip estimate uses σ > 0 and μ = Δ/(2W). Completing the
square keeps the contribution of the sum of the signed samples. -/
theorem stability {σ μ : ℝ} (hσ : 0 ≤ σ)
    (work : ∀ v : ι → ℝ, σ * (∑ i, v i ^ 2) + μ * (∑ i, v i) ^ 2 ≤ ∑ i, v i * K v i)
    (hf : Monotone f)
    (left : ∀ i, q i = f (S i - K q i)) (right : ∀ i, q' i = f (S' i - K q' i)) :
    σ^2 * (∑ i, (q - q') i ^ 2) + 2*σ*μ * (∑ i, (q - q') i) ^ 2 ≤
      ∑ i, (S - S') i ^ 2 := by
  have bound := (work (q - q')).trans (compare hf left right)
  have square : 2*σ * (∑ i, (q - q') i * (S - S') i) ≤
      σ^2 * (∑ i, (q - q') i ^ 2) + ∑ i, (S - S') i ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      linarith only [sq_nonneg (σ * (q - q') i - (S - S') i)]
  linarith only [square, mul_le_mul_of_nonneg_left bound hσ]

end Water.WallWork
