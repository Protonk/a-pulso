import APulso.EdgeDisc
import APulso.EdgeIteration
import Mathlib.Analysis.SpecificLimits.Normed

/-! The two incompatible bounds on the derivatives along one edge.
The time disc and the identification of the derivatives with the
polynomial coefficients are explicit inputs. -/

namespace APulso.EdgeDisc
open Filter Finset EdgeIteration
open scoped Topology
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {W : ι → ℂ → E} {height freq : ι → ℝ} {z : ℂ} {R H C M : ℝ}

private theorem faster {a b L U : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : 0 ≤ L) (hu : 0 ≤ U) (d : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (d + 2 * (n:ℝ) + 1) * U * (L / n) ^ n < a * b ^ n := by
  have half : (1:ℝ)/2 < 1 := by norm_num
  have decay : Tendsto (fun n : ℕ => ((d : ℝ) + 2*n + 1) * U * (1/2)^n) atTop (𝓝 0) := by
    have small := tendsto_self_mul_const_pow_of_lt_one (by norm_num) half
    have unit := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) half
    have lim := ((unit.const_mul ((d:ℝ)+1)).add (small.const_mul 2)).mul_const U
    simp only [mul_zero, add_zero, zero_mul] at lim
    exact lim.congr (fun n => by ring)
  obtain ⟨n,hn,large,low⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*L/b))).and
      (decay.eventually (gt_mem_nhds ha)))).exists
  have np : 0 < (n:ℝ) := by positivity
  have cap : L / n ≤ 1/2 * b := (div_le_iff₀ np).mpr (by linarith only [(div_lt_iff₀ hb).mp large])
  refine ⟨n,hn,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) cap n) (by positivity)) ?_⟩
  rw [mul_pow, ← mul_assoc]
  exact mul_lt_mul_of_pos_right low (by positivity)

/-- A linear number of high rows cannot carry a geometric lower bound
for their total Taylor coefficient at order 2n+1. -/
theorem Control.no_geometric_lower (h : Control W height freq z R H C M)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℕ) (k : ℕ → ℕ → ι)
    (high : ∀ n : ℕ, 0 < n → ∀ i < d + 2*n + 1, 2 * (n:ℝ) ≤ height (k n i))
    (low : ∀ n : ℕ, 0 < n → a * b ^ n ≤
      ∑ i ∈ range (d + 2*n + 1),
        ‖iteratedDeriv (2*n+1) (W (k n i)) z‖ / ((2*n+1).factorial : ℝ)) : False := by
  have hR := h.radius
  have hM := h.mass
  have hL : 0 ≤ factor R H C := by
    have := h.scale
    have := h.cost
    unfold factor
    positivity
  obtain ⟨n,hn,lt⟩ := faster ha hb (L := factor R H C * (2/R)^2)
    (U := M * (2/R)) (by positivity) (by positivity) d
  apply lt.not_ge
  refine (low n hn).trans ((sum_le_sum fun i hi =>
    h.taylor_bound hn (high n hn i (mem_range.mp hi)) (2*n+1)).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, card_range, pow_succ (2/R), pow_mul,
    show factor R H C * (2/R)^2 / n = (factor R H C / n) * (2/R)^2 by ring, mul_pow]
  push_cast
  ring

/-- No interior time disc can realize the whole sequence of edge derivatives.
Here m = d−2, A and B are the moduli at the edge endpoints, c is the
oriented area, and K is the absolute multiplier in §1.28.12. Only the
even levels j = 2n are required. -/
theorem Control.no_edge (h : Control W height freq z R H C M)
    (m : ℕ) (k : ℕ → ℕ → ι) {K A B c : ℝ}
    (hK : 0 < K) (hA : 0 < A) (hB : 0 < B) (hc : c ≠ 0)
    (high : ∀ n : ℕ, 0 < n → ∀ i ≤ m + 2*n + 2, 2 * (n:ℝ) ≤ height (k n i))
    (rows : ∀ n : ℕ, 0 < n → ∀ i ≤ m + 2*n + 2,
      ‖iteratedDeriv (2*n+1) (W (k n i)) z‖ =
        K * |(lifted c (2*n) m).coeff i| * A ^ (m + 2*n + 2 - i) * B ^ i) : False := by
  have hm : 0 < min A B / 2 := by positivity
  refine h.no_geometric_lower (a := K * (min A B / 2) ^ (m + 2))
    (b := |c| ^ 2 * (min A B / 2) ^ 2) (by positivity) (by positivity) (m+2) k
    (fun n hn i hi => high n hn i (by omega)) ?_
  intro n hn
  rw [show m + 2 + 2*n + 1 = m + 2*n + 2 + 1 by omega]
  refine le_trans (le_of_eq ?_) (restored_bound c (2*n) m hK.le hA.le hB.le
    (fun i => ‖iteratedDeriv (2*n+1) (W (k n i)) z‖) (rows n hn))
  rw [show m+2*n+2 = (m+2)+2*n by omega]
  simp only [pow_add, pow_mul, mul_pow]
  ring

end
end APulso.EdgeDisc
