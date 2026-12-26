import APulso.KickOrders
import APulso.ReturnLimit

/-! What one terminal row, measured for kick amplitudes accumulating at
zero, tells us exactly. The same profile difference must work at every kick. -/

namespace APulso.Nine
open Toromi Toromi.SuccessorProcedure Set Filter
open scoped Topology
noncomputable section

variable {a b : ℝ → ℝ} {s H ε : ℝ} {z : ℝ → ℤ → ℝ → ℂ}

private theorem part_zero (a : ℝ → ℝ) (ε s H : ℝ) (m : ℤ) (n : ℕ)
    (h : ∀ k < n, order a s k m H = 0) : seriesPart a ε s n m H = 0 := by
  apply Finset.sum_eq_zero
  exact fun k hk => by rw [term, h k (Finset.mem_range.mp hk), zero_smul]

/-- A zero of a single probe bounds the next coefficient whenever
all the previous coefficients vanish at this clock. The error can
be estimated on a common larger interval for a moving clock. -/
theorem RowSystem.order_le_of_zero {w : ℤ → ℝ → ℂ} (hw : RowSystem w a ε s H)
    (ca : Continuous a) (ne : ε ≠ 0) (small : |ε| * (H-s) < 1)
    (n : ℕ) (m : ℤ) {t : ℝ} (ht : t ∈ Icc s H) (zero : w m t = 0)
    (earlier : ∀ k < n, order a s k m t = 0) :
    |order a s n m t| ≤ (H-s)^n * feedbackCost a ε s H := by
  have err := hw.order_error ca small n m t ht
  rw [zero, zero_sub, norm_neg, seriesPart_succ, part_zero a ε s t m n earlier, zero_add,
    term, norm_smul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_assoc, mul_comm |order a s n m t|] at err
  exact le_of_mul_le_mul_left err (pow_pos (abs_pos.mpr ne) _)

/-- Successive recovery from a set of zeros accumulating at zero.
There is no requirement that it contain an interval or both signs. -/
theorem orders_of_zeros (ca : Continuous a) (m : ℤ)
    (h : ∃ᶠ ε in 𝓝[≠] (0:ℝ), RowSystem (z ε) a ε s H ∧ z ε m H = 0)
    (st : s ≤ H) (n : ℕ) : order a s n m H = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra bad
    have lim : Tendsto (fun ε => (H-s)^n * feedbackCost a ε s H)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (feedbackCost_tendsto a s H).const_mul ((H-s)^n)
    obtain ⟨ε,⟨hz,zero⟩,⟨ne,small⟩,lt⟩ :=
      (h.and_eventually ((small_feedback s H).and
        (lim.eventually_lt_const (abs_pos.mpr bad)))).exists
    exact (not_le_of_gt lt) (hz.order_le_of_zero ca ne small n m (right_mem_Icc.mpr st) zero ih)

/-- Conversely the terminal coefficients determine the row on the
whole smallness interval, wherever the replay exists. -/
theorem RowSystem.zero_of_orders {w : ℤ → ℝ → ℂ} (hw : RowSystem w a ε s H)
    (ca : Continuous a) (st : s ≤ H) (small : |ε| * (H-s) < 1) (m : ℤ)
    (h : ∀ n, order a s n m H = 0) : w m H = 0 := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (abs_nonneg ε) (sub_nonneg.mpr st)) small).mul_const (feedbackCost a ε s H)
  rw [zero_mul] at lim
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  apply Eventually.of_forall
  intro n
  have err := hw.order_error ca small n m H (right_mem_Icc.mpr st)
  rwa [part_zero a ε s H m _ (fun k _ => h k), sub_zero] at err

variable {u v : ℝ → ℝ → State}

/-- Subtract two normalized replays, preserving the exact zero test. -/
theorem row_difference (hu : RowSystem (change (u ε) a ε) a ε s H)
    (hv : RowSystem (change (v ε) b ε) b ε s H) (ne : ε ≠ 0) (st : s ≤ H)
    (small : |ε| * (H-s) < 1) :
    RowSystem (change (u ε) a ε - change (v ε) b ε) (a-b) ε s H ∧
    (test (u ε H) = test (v ε H) ↔ (change (u ε) a ε - change (v ε) b ε) 1 H = 0) := by
  constructor
  · have h := hu.combine hv 1 (-1)
    rw [show mix 1 (-1) a b = a-b by funext t; simp [mix, sub_eq_add_neg]] at h
    simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h
    exact h
  · simp only [Pi.sub_apply, sub_eq_zero, change, x_row, if_neg (by decide : (1:ℤ) ≠ 0),
      sub_zero, (driven_rows hu ne st small).1, (driven_rows hv ne st small).1,
      div_left_inj' (show (ε:ℂ) ≠ 0 by exact_mod_cast ne),
      mul_right_inj' (neg_ne_zero.mpr Complex.I_ne_zero), Complex.ofReal_inj]

/-- A single terminal test at accumulating amplitudes agrees exactly
when all even transfer orders of the profile difference vanish. -/
theorem one_clock_iff (ca : Continuous a) (cb : Continuous b) (st : s ≤ H)
    (hu : ∀ᶠ ε in 𝓝[≠] (0:ℝ), RowSystem (change (u ε) a ε) a ε s H)
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), RowSystem (change (v ε) b ε) b ε s H) :
    (∃ᶠ ε in 𝓝[≠] (0:ℝ), test (u ε H) = test (v ε H)) ↔
      ∀ n : ℕ, order (a-b) s (2*n) 1 H = 0 := by
  have data := hu.and (hv.and (small_feedback s H))
  constructor
  · intro h n
    apply orders_of_zeros (z := fun ε => change (u ε) a ε - change (v ε) b ε)
      (ca.sub cb) _ _ st
    apply (h.and_eventually data).mono
    rintro ε ⟨eq,h₁,h₂,ne,small⟩
    have d := row_difference h₁ h₂ ne st small
    exact ⟨d.1,d.2.mp eq⟩
  · intro h
    apply Eventually.frequently
    filter_upwards [data] with ε he
    obtain ⟨h₁,h₂,ne,small⟩ := he
    have d := row_difference h₁ h₂ ne st small
    apply d.2.mpr
    apply d.1.zero_of_orders (ca.sub cb) st small
    intro n
    by_cases p : n % 2 = 0
    · convert h (n/2) using 2
      omega
    exact order_parity _ _ _ _ (by omega) _

end
end APulso.Nine
