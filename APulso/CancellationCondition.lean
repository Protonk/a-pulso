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

end
end APulso.Agreement
