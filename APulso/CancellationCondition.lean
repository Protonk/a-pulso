import APulso.CancellationCoast

/-! Perturb the two entries in the subtraction. The intervening rows
must be prescribed again so the first m orders continue to vanish. -/

namespace APulso.Agreement
open OddPair Set
noncomputable section

/-- The derivative of order m when the preceding orders vanish. -/
def response (m : ℕ) (t A B : ℝ) : ℝ :=
  step t ^ m * (B - delay (m+1) t * A)

variable {ε A B U V H t : ℝ} {m : ℕ}

theorem response_change (m : ℕ) (t : ℝ) (hA : |U - A| ≤ ε * |A|)
    (hB : |V - B| ≤ ε * |B|) :
    |response m t U V - response m t A B| ≤
      step t ^ m * (ε * (|B| + delay (m+1) t * |A|)) := by
  have p : 0 < step t ^ m := by unfold step; positivity
  have q := (delay_posExp (m+1)).nonneg t
  unfold response
  rw [← mul_sub, abs_mul, abs_of_pos p, show V - delay (m+1) t * U -
    (B - delay (m+1) t * A) = (V - B) - delay (m+1) t * (U - A) by ring]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) p.le
  rw [abs_mul, abs_of_nonneg q]
  exact (add_le_add hB (mul_le_mul_of_nonneg_left hA q)).trans_eq (by ring)

/-- Attain the bound by moving the two terms apart on an actual arc. -/
theorem coast_change (m : ℕ) (A B : ℝ) (ht : t ∈ Ico 0 H) (he : 0 ≤ ε) :
    ∃ a, OnCoast a (m+1) H ∧
      (∀ k < m, jet k (reversed a 1) t = 0) ∧ |a 0 t - A| = ε * |A| ∧
      |reversed a (m+1) t - B| = ε * |B| ∧
      |jet m (reversed a 1) t - response m t A B| =
        step t ^ m * (ε * (|B| + delay (m+1) t * |A|)) := by
  obtain ⟨a,h,lo,quiet,hi⟩ := coast_delay m (A - ε * |A|) (B + ε * |B|) ht
  refine ⟨a,h,quiet,?_,?_,?_⟩
  · rw [lo, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  · rw [hi, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  rw [h.law.delay_rate m ht quiet, lo, hi, response]
  have q := (delay_posExp (m+1)).nonneg t
  have p : 0 < step t := by unfold step; positivity
  exact (congrArg abs (show step t ^ m * (B + ε * |B| - delay (m+1) t * (A - ε * |A|)) -
    step t ^ m * (B - delay (m+1) t * A) =
    step t ^ m * (ε * (|B| + delay (m+1) t * |A|)) by ring)).trans
    (abs_of_nonneg (by positivity))

/-- The common factor drops out of the sharp relative change.
The denominator is strictly positive exactly off the cancellation. -/
theorem relative_change (m : ℕ) (t A B ε : ℝ) (hne : B ≠ delay (m+1) t * A) :
    0 < |response m t A B| ∧
    step t ^ m * (ε * (|B| + delay (m+1) t * |A|)) / |response m t A B| =
      ε * (|B| + delay (m+1) t * |A|) / |B - delay (m+1) t * A| := by
  have p : 0 < step t ^ m := by unfold step; positivity
  rw [response, abs_mul, abs_of_pos p]
  exact ⟨mul_pos p (abs_pos.mpr (sub_ne_zero.mpr hne)), mul_div_mul_left _ _ p.ne'⟩

/-- Exact criterion for cancelling one more order by perturbing the two
entries and keeping the earlier orders zero. The undivided form also
covers two zero terms. -/
theorem coast_cancel_iff (ht : t ∈ Ico 0 H) (he : 0 ≤ ε) :
    (∃ a, OnCoast a (m+1) H ∧
      (∀ k < m+1, jet k (reversed a 1) t = 0) ∧
      |a 0 t - A| ≤ ε * |A| ∧ |reversed a (m+1) t - B| ≤ ε * |B|) ↔
      |B - delay (m+1) t * A| ≤ ε * (|B| + delay (m+1) t * |A|) := by
  have q := (delay_posExp (m+1)).nonneg t
  constructor
  · rintro ⟨a,h,quiet,lo,hi⟩
    have tie := (h.law.delay_iff (m+1) ht).mp quiet (m+1) le_rfl
    rw [tie] at hi
    rw [show B - delay (m+1) t * A = delay (m+1) t * (a 0 t - A) -
      (delay (m+1) t * a 0 t - B) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg q]
    exact (add_le_add (mul_le_mul_of_nonneg_left lo q) hi).trans_eq (by ring)
  intro bound
  let S := |B| + delay (m+1) t * |A|
  have move : ∃ c, |c| ≤ ε ∧ B - delay (m+1) t * A = c * S := by
    rcases (show 0 ≤ S by unfold S; positivity).eq_or_lt with h | h
    · change |B - delay (m+1) t * A| ≤ ε * S at bound
      rw [← h, mul_zero] at bound
      exact ⟨0,by simpa,by rw [zero_mul]; exact abs_nonpos_iff.mp bound⟩
    refine ⟨(B - delay (m+1) t * A) / S, ?_, (div_mul_cancel₀ _ h.ne').symm⟩
    rwa [abs_div,abs_of_pos h,div_le_iff₀ h]
  obtain ⟨c,hc,eq⟩ := move
  let U := A + c * |A|
  obtain ⟨a,h,lo,quiet,hi⟩ := coast_delay m U (B - c * |B|) ht
  refine ⟨a,h,?_,?_,?_⟩
  · apply (h.law.delay_iff (m+1) ht).mpr
    intro j hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · exact (h.law.delay_iff m ht).mp quiet j (Nat.le_of_lt_succ lt)
    rw [lo,hi]
    unfold S at eq
    unfold U
    linear_combination eq
  · rw [lo]
    unfold U
    rw [add_sub_cancel_left,abs_mul,abs_abs]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  · rw [hi,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_abs]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

end
end APulso.Agreement
