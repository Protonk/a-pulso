import APulso.HeatMoments
import APulso.RateSpacing

/-! How accurately a bounded family of scalar weights isolates one
coefficient of an absolutely summable vector series. -/

namespace APulso.RateAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {c : ℕ → E} {r : ℕ} {M ε : ℝ}

theorem isolate (hc : Summable (fun n => ‖c n‖)) (hM : ∑' n, ‖c n‖ ≤ M)
    (he : 0 ≤ ε) {w : ℕ → ℝ}
    (hw : ∀ n, |w n - (if n = r then 1 else 0)| ≤ ε) :
    ‖(∑' n, w n • c n) - c r‖ ≤ ε * M := by
  let d (n : ℕ) := w n • c n - (if n = r then c r else 0)
  have bound (n : ℕ) : ‖d n‖ ≤ ε * ‖c n‖ := by
    have eq : d n = (w n - (if n = r then 1 else 0)) • c n := by
      by_cases hn : n = r <;> simp [d, hn, sub_smul]
    rw [eq, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)
  have sn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound (hc.mul_left ε)
  have hd := Summable.of_norm_bounded (hc.mul_left ε) bound
  have total : HasSum (fun n => w n • c n) ((∑' n, d n) + c r) := by
    simpa [d] using hd.hasSum.add (hasSum_ite_eq r (c r))
  rw [total.tsum_eq, add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum bound
    (hc.mul_left ε)).trans (tsum_mul_left.le.trans (mul_le_mul_of_nonneg_left hM he)))

/-- Isolating one coefficient to an error smaller than its norm
rules out the geometric bound at every order simultaneously. -/
theorem finite_order {q : ℝ} {w : ℕ → ℝ} (hc : Summable (fun n => ‖c n‖))
    (hM : ∑' n, ‖c n‖ ≤ M) (he : 0 ≤ ε)
    (hw : ∀ n, |w n - (if n = r then 1 else 0)| ≤ ε)
    (small : ε * M < ‖c r‖) (hq : 0 ≤ q) (hlt : q < 1) :
    ∃ m : ℕ, 2 * M * q^(2*m) < ‖∑' n, w n • c n‖ := by
  have pos : 0 < ‖∑' n, w n • c n‖ := by
    have h := norm_sub_le (∑' n, w n • c n) ((∑' n, w n • c n) - c r)
    rw [sub_sub_cancel] at h
    linarith only [h, small, isolate hc hM he hw]
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sq_nonneg q) (show q^2 < 1 by nlinarith)).const_mul (2*M)
  rw [mul_zero] at decay
  obtain ⟨m, hm⟩ := (decay.eventually (gt_mem_nhds pos)).exists
  exact ⟨m, by simpa only [pow_mul] using hm⟩

open RateSpacing

theorem repeated {R q : ℝ} (hr : 0 < r) (hR : 0 < R) (N : ℕ)
    (hc : Summable (fun n => ‖c n‖)) (hM : ∑' n, ‖c n‖ ≤ M)
    (small : 2 * (1 / (R * gap r)) ^ N * M < ‖c r‖) (hq : 0 ≤ q) (hlt : q < 1) :
    ∃ m : ℕ, 2 * M * q^(2*m) < ‖∑' n, weight n r R N • c n‖ := by
  have := gap_pos r
  exact finite_order hc hM (by positivity) (fun n => weight_bound n hr hR N) small hq hlt

end APulso.RateAverage
