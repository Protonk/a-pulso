import APulso.Agreement
import Mathlib.Analysis.Real.Sqrt

/-! Recovering the common rows from one or two odd rates. We count
the conjugate keys and both signs of the transverse frequency, with
just two keys at the central level. -/

namespace APulso.Agreement
open Finset OddPair
noncomputable section

/-- A quarter of the W₋₁ weight at the common level 2k. -/
def weight (k : ℕ) : ℝ :=
  if k = 0 then 1/2 else (Real.sqrt (1 + 4*(k : ℝ)^2))⁻¹

def price (N : ℕ) : ℝ := ∑ k ∈ range (N+1), weight k

def commonSize (e : ℕ → ℝ) (N : ℕ) : ℝ :=
  4 * ∑ k ∈ range (N+1), weight k * |e k|

def firstSize (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  4 * ∑ k ∈ range (N+1), |v k|

def secondSize (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  4 * ∑ k ∈ range (N+1), |w k| / rate (2*k+1)

theorem weight_pos (k : ℕ) : 0 < weight k := by
  unfold weight
  split <;> positivity

theorem weight_le_inv {k : ℕ} (hk : 0 < k) : weight k ≤ (2*(k : ℝ))⁻¹ := by
  rw [weight, if_neg hk.ne']
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  linarith

theorem price_mono : Monotone price := by
  intro k n h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun i _ _ => (weight_pos i).le)

/-- Summation by parts keeps the boundary contribution explicit. -/
private theorem parts (e : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N+1), weight k * |e k| =
    (∑ k ∈ range (N+1), price k * (|e k| - |e (k+1)|)) + price N * |e (N+1)| := by
  induction N with
  | zero => simp [price]; ring
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (N+1)]
    have shift : price (N+1) = price N + weight (N+1) := by
      unfold price
      rw [sum_range_succ]
    rw [shift]
    ring

/-- With a known zero just beyond the cutoff, the cumulative weights
give the cost of determining the shared rows from the first rates. -/
theorem one_rate {d : ℝ} (hd : 0 ≤ d) {e : ℕ → ℝ} {N : ℕ} (last : e (N+1) = 0) :
    d * commonSize e N ≤ price N * firstSize (transfer d e) N := by
  unfold commonSize firstSize
  rw [parts, last, abs_zero, mul_zero, add_zero, mul_left_comm, mul_left_comm (price N)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro k hk
  rw [transfer, abs_mul, abs_of_nonneg hd, mul_left_comm]
  have hp : 0 ≤ price k := sum_nonneg (fun i _ => (weight_pos i).le)
  have up := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (e k) (e (k+1))) hd
  exact (mul_le_mul_of_nonneg_left up hp).trans
    (mul_le_mul_of_nonneg_right (price_mono (Nat.le_of_lt_succ (mem_range.mp hk)))
      (mul_nonneg hd (abs_nonneg _)))

/-- Common entries tied from the centre through level 2N. -/
def plateau (N : ℕ) (A : ℝ) (k : ℕ) : ℝ := if k ≤ N then A else 0

theorem plateau_transfer (N : ℕ) (A d : ℝ) (k : ℕ) :
    transfer d (plateau N A) k = if k = N then d * A else 0 := by
  unfold transfer plateau
  split_ifs <;> first | omega | ring

theorem plateau_sizes (N : ℕ) (A d : ℝ) :
    commonSize (plateau N A) N = 4 * price N * |A| ∧
    firstSize (transfer d (plateau N A)) N = 4 * |d*A| := by
  constructor
  · unfold commonSize price
    rw [mul_assoc, sum_mul]
    congr 1
    exact sum_congr rfl fun k hk => by
      rw [plateau, if_pos (Nat.le_of_lt_succ (mem_range.mp hk))]
  · unfold firstSize
    rw [sum_eq_single N, plateau_transfer, if_pos rfl]
    · intro k _ ne
      simp [plateau_transfer, ne]
    · simp

theorem price_iff {N : ℕ} {d K : ℝ} (hd : 0 < d) :
    (∀ e : ℕ → ℝ, e (N+1) = 0 →
      d * commonSize e N ≤ K * firstSize (transfer d e) N) ↔ price N ≤ K := by
  constructor
  · intro bound
    have h := bound (plateau N 1) (by simp [plateau])
    obtain ⟨l,r⟩ := plateau_sizes N 1 d
    rw [l, r, abs_one, mul_one, mul_one, abs_of_pos hd] at h
    exact (mul_le_mul_iff_right₀ hd).mp (by linarith)
  · intro hk e last
    apply (one_rate hd.le last).trans
    exact mul_le_mul_of_nonneg_right hk (by unfold firstSize; positivity)

private theorem coefficients (k : ℕ) :
    weight k * (1 + rate (2*k+1) + rate (2*k+2)) ≤ 5/4 * (4 * ↑(2*k+1 : ℕ)) ∧
    weight k * rate (2*k+1) ≤ 1/2 * (4 * ↑(2*k+1 : ℕ)) := by
  rcases eq_or_ne k 0 with rfl | ne
  · norm_num [weight, rate]
  have hk := Nat.pos_of_ne_zero ne
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
  have h2 : 0 < 2 * (k : ℝ) := by positivity
  constructor
  · apply (mul_le_mul_of_nonneg_right (weight_le_inv hk) (by unfold rate; positivity)).trans
    apply (inv_mul_le_iff₀ h2).mpr
    unfold rate
    push_cast
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  · apply (mul_le_mul_of_nonneg_right (weight_le_inv hk) (by unfold rate; positivity)).trans
    apply (inv_mul_le_iff₀ h2).mpr
    unfold rate
    push_cast
    nlinarith [sq_nonneg ((k : ℝ) - 1)]

/-- The two rates at just the next odd level bound one common row.
This uses the identity in Window.two_rates before division by d. -/
theorem row_price {k : ℕ} {d e v w : ℝ} (hd : 0 ≤ d)
    (h : w + (1 + rate (2*k+1) + rate (2*k+2)) * v = 4 * ↑(2*k+1 : ℕ) * d * e) :
    d * (weight k * |e|) ≤ 5/4 * |v| + 1/2 * (|w| / rate (2*k+1)) := by
  let D : ℝ := 4 * ↑(2*k+1 : ℕ)
  let R := 1 + rate (2*k+1) + rate (2*k+2)
  have hD : 0 < D := by unfold D; positivity
  have hR : 0 < R := by unfold R rate; positivity
  have hq : 0 < rate (2*k+1) := by unfold rate; positivity
  obtain ⟨hv, hw⟩ := coefficients k
  have vbound : weight k * R * |v| ≤ 5/4 * D * |v| :=
    mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have wbound : weight k * |w| ≤ 1/2 * D * (|w| / rate (2*k+1)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hq).mpr
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  apply (mul_le_mul_iff_right₀ hD).mp
  calc
    D * (d * (weight k * |e|)) = weight k * |w + R * v| := by
      change w + R * v = D * d * e at h
      rw [h, abs_mul, abs_mul, abs_of_pos hD, abs_of_nonneg hd]
      ring
    _ ≤ weight k * (|w| + |R * v|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (weight_pos k).le
    _ ≤ D * (5/4 * |v| + 1/2 * (|w| / rate (2*k+1))) := by
      rw [abs_mul, abs_of_pos hR, mul_add, ← mul_assoc (weight k)]
      exact (add_le_add wbound vbound).trans_eq (by ring)

/-- Two rates give a bound independent of N. There is no requirement
on the common value beyond the cutoff. -/
theorem two_rates {e v w : ℕ → ℝ} {d : ℝ} {N : ℕ} (hd : 0 ≤ d)
    (h : ∀ k ≤ N, w k + (1 + rate (2*k+1) + rate (2*k+2)) * v k =
      4 * ↑(2*k+1 : ℕ) * d * e k) :
    d * commonSize e N ≤ 5/4 * firstSize v N + 1/2 * secondSize w N := by
  unfold commonSize firstSize secondSize
  rw [mul_left_comm, mul_left_comm (5/4 : ℝ), mul_left_comm (1/2 : ℝ), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun k hk => row_price hd (h k (Nat.le_of_lt_succ (mem_range.mp hk)))

end
end APulso.Agreement
