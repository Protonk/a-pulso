import APulso.WatchPhases
import APulso.OneReading

/-! A change of phase leaves every unweighted integral unchanged.
Weight by exponential decay and the same translations encode the roster. -/

namespace APulso.WatchWater
open Set Real MeasureTheory
noncomputable section

variable {H : ℝ} {m : ℕ} {B : ℝ → ℝ}

private def moment (H : ℝ) (m : ℕ) (B : ℝ → ℝ) (k : ℝ) :=
  ∫ t in -H..H, exp (k*t) * (B (phasePulse H m t) - B 0)

/- After translation the integration window still contains the support. -/
private theorem translate {f : ℝ → ℝ} {c : ℝ} (hc : c ∈ Ioo 0 H)
    (off : ∀ t, t+c ∉ Ioo 0 H → f t = 0) :
    (∫ t in 0..H, f (t-c)) = ∫ t in -H..H, f t := by
  rw [intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le (by linarith [hc.1, hc.2] : 0-c ≤ H-c),
    intervalIntegral.integral_of_le (by linarith [hc.1, hc.2] : -H ≤ H)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  · intro t ht
    apply off
    intro h
    exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro t ht
    apply off
    intro h
    exact ht ⟨by linarith [h.1, hc.2], by linarith [h.2, hc.1]⟩

private theorem shifted_moment (hH : 0 < H) (B : ℝ → ℝ) (k : ℝ)
    (mask : Fin m → Bool) (i : Fin m) :
    (∫ t in 0..H, exp (k*t) * (B (phasePulse H m (t - phaseCenter H mask i)) - B 0)) =
      exp (k * phaseCenter H mask i) * moment H m B k := by
  let c := phaseCenter H mask i
  let f (t : ℝ) := exp (k*t) * (B (phasePulse H m t) - B 0)
  have hc : c ∈ Ioo 0 H := by
    unfold c phaseCenter
    split
    · exact early_mem hH i
    · exact late_mem hH i
  have off (t : ℝ) (ht : t+c ∉ Ioo 0 H) : f t = 0 := by
    simp [f, phasePulse_off hH mask i ht]
  calc
    _ = ∫ t in 0..H, exp (k*c) * f (t-c) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [f]
      rw [← mul_assoc, ← Real.exp_add, show k*c + k*(t-c) = k*t by ring]
    _ = _ := by rw [intervalIntegral.integral_const_mul, translate hc off]; rfl

private theorem decompose (hH : 0 < H) (hB : Continuous B) (k : ℝ)
    (mask : Fin m → Bool) :
    (∫ t in 0..H, exp (k*t) * B ((phasePlan hH mask).x t)) =
      (∫ t in 0..H, exp (k*t) * B 0) +
        ∑ i, exp (k * phaseCenter H mask i) * moment H m B k := by
  let F (i : Fin m) (t : ℝ) :=
    exp (k*t) * (B (phasePulse H m (t - phaseCenter H mask i)) - B 0)
  have one (i : Fin m) : Continuous (F i) := by
    have cp := phasePulse_cont H m
    unfold F
    fun_prop
  have all : Continuous (fun t => ∑ i, F i t) :=
    continuous_finsetSum _ (fun i _ => one i)
  have base : Continuous (fun t : ℝ => exp (k*t) * B 0) := by fun_prop
  calc
    _ = ∫ t in 0..H, exp (k*t) * B 0 + ∑ i, F i t := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [F]
      rw [phasePlan_sum hH mask B t, mul_add, Finset.mul_sum]
    _ = _ := by
      rw [intervalIntegral.integral_add (base.intervalIntegrable _ _) (all.intervalIntegrable _ _),
        intervalIntegral.integral_finsetSum (f := F) (fun i _ => (one i).intervalIntegrable _ _)]
      exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => shifted_moment hH B k mask i))

/-- Every pulse contributes the same integral, early or late. -/
theorem phasePlan_integral (hH : 0 < H) (hB : Continuous B) (a b : Fin m → Bool) :
    (∫ t in 0..H, B ((phasePlan hH a).x t)) = ∫ t in 0..H, B ((phasePlan hH b).x t) := by
  have ha := decompose hH hB 0 a
  have hb := decompose hH hB 0 b
  simp only [zero_mul, exp_zero, one_mul] at ha hb
  exact ha.trans hb.symm

private theorem moment_neg (hH : 0 < H) (hB : Continuous B)
    (drop : ∀ x ∈ Ioc (0:ℝ) 1, B x < B 0) (k : ℝ) (m : ℕ) :
    moment H m B k < 0 := by
  let f (t : ℝ) := exp (k*t) * (B (phasePulse H m t) - B 0)
  have cont : Continuous f := by
    have cp := phasePulse_cont H m
    unfold f
    fun_prop
  have weak (t : ℝ) : f t ≤ 0 := by
    obtain ⟨lo, hi⟩ := phasePulse_range H m t
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    rcases lo.eq_or_lt with zero | pos
    · rw [← zero, sub_self]
    exact (sub_neg.mpr (drop _ ⟨pos,hi⟩)).le
  have strict : f 0 < 0 := by
    simpa [f, phasePulse_top] using sub_neg.mpr (drop 1 ⟨zero_lt_one, le_rfl⟩)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show -H < H by linarith) cont.continuousOn (continuous_const (y := (0:ℝ))).continuousOn
    (fun t _ => weak t) ⟨0, ⟨by linarith, hH.le⟩, strict⟩
  rw [intervalIntegral.integral_zero] at h
  exact h

private theorem heat_center (H : ℝ) (mask : Fin m → Bool) (i : Fin m) :
    exp (-5 * phaseCenter H mask i) =
      exp (-5 * late H i) +
        (exp (-5 * (H/m/4)) - exp (-5 * (3*(H/m)/4))) *
          (if mask i then exp (-5 * (H/m)) ^ i.val else 0) := by
  cases bit : mask i
  · simp [phaseCenter, bit]
  · simp only [phaseCenter, bit, ↓reduceIte, ← Real.exp_nat_mul]
    rw [show -5 * early H i = -5 * (H/m/4) + i.val * (-5 * (H/m)) by unfold early; ring,
        show -5 * late H i = -5 * (3*(H/m)/4) + i.val * (-5 * (H/m)) by unfold late; ring,
        exp_add, exp_add]
    ring

/-- The offset is the all-late integral. Every hit advances its pulse by
half a cell, multiplying its contribution by the same heat factor. -/
theorem phasePlan_moment (hH : 0 < H) (hm : 0 < m) (hB : Continuous B)
    (drop : ∀ x ∈ Ioc (0:ℝ) 1, B x < B 0) :
    ∃ base gain : ℝ, gain < 0 ∧ ∀ mask : Fin m → Bool,
      (∫ t in 0..H, exp (-5*t) * B ((phasePlan hH mask).x t)) =
        base + gain * OneReading.reading (exp (-5*(H/m))) mask := by
  let gain := (exp (-5 * (H/m/4)) - exp (-5 * (3*(H/m)/4))) * moment H m B (-5)
  refine ⟨(∫ t in 0..H, exp (-5*t) * B 0) + ∑ i : Fin m,
    exp (-5 * late H i) * moment H m B (-5), gain, ?_, ?_⟩
  · have hd : (0:ℝ) < H/m := by positivity
    exact mul_neg_of_pos_of_neg
      (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (moment_neg hH hB drop (-5) m)
  intro mask
  rw [decompose hH hB (-5) mask, OneReading.reading, add_assoc, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro i _
  rw [heat_center]
  unfold gain
  ring

/-- A single exponentially weighted integral determines the whole roster. -/
theorem phasePlan_injective (hH : 0 < H) (hm : 0 < m) (hB : Continuous B)
    (drop : ∀ x ∈ Ioc (0:ℝ) 1, B x < B 0) (short : 5*(H/m) < 1 / 2^(m+1)) :
    Function.Injective (fun mask : Fin m → Bool =>
      ∫ t in 0..H, exp (-5*t) * B ((phasePlan hH mask).x t)) := by
  obtain ⟨base, gain, neg, read⟩ := phasePlan_moment hH hm hB drop
  intro a b eq
  dsimp only at eq
  rw [read, read] at eq
  exact OneReading.heat_injective (by positivity) short
    (mul_left_cancel₀ neg.ne (add_left_cancel eq))

end
end APulso.WatchWater
