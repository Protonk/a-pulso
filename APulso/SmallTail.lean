import APulso.Heat
import Toromi.LifetimeTail

/-! A quadratic switch-off estimate at rest. On a small unforced coast,
a second use of Wiener interpolation inserts the initial inverse-frequency
mass in front of the total dissipation. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set MeasureTheory
noncomputable section

private theorem dissipation (a : State) {T C : ℝ} (ht : T ∈ (flowPrefix a).attained)
    (pre : ∀ t ∈ (flowPrefix a).attained, minusOne (PeriodicIVP.flow.value a t).val ≤ C) :
    let D := ∫ s in 0..T, plusOne (PeriodicIVP.flow.value a s).val
    minusOne (PeriodicIVP.flow.value a T).val + D ≤ minusOne a.val + flowAction a T / 2 ∧
    flowAction a T ≤ C * D := by
  intro D
  have live : before (PeriodicIVP.flow.limit a) (0 + T) := by simpa using ht.2
  constructor
  · have law := self_integrated a (b := 0) le_rfl ht.1 live
    simpa only [zero_add, PeriodicIVP.flow.initial, intervalIntegral.integral_div,
      D, flowAction, flowDensity] using law
  · have c := (self_masses a (b := 0) le_rfl ht.1 live).2.2
    simp only [zero_add] at c
    unfold D flowAction
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1
      ((density_cont a ht.1 ht.2).intervalIntegrable_of_Icc ht.1)
      ((c.const_mul C).intervalIntegrable_of_Icc ht.1)
    intro t h
    apply (wiener_interpolation (PeriodicIVP.flow.value a t)).trans
    apply mul_le_mul_of_nonneg_right (pre t ⟨h.1, fun n hn => h.2.trans_lt (ht.2 n hn)⟩)
    exact tsum_nonneg fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

/-- Below unit mass, no attained unforced state exceeds the initial mass. -/
theorem small_nonincreasing (a : State) (hx : minusOne a.val < 1) {T : ℝ}
    (ht : T ∈ (flowPrefix a).attained) :
    minusOne (PeriodicIVP.flow.value a T).val ≤ minusOne a.val := by
  have pre (t : ℝ) (h : t ∈ (flowPrefix a).attained) :
      minusOne (PeriodicIVP.flow.value a t).val ≤ 1 := by
    have b := (small_tail a (b := 0) le_rfl h.1 (by simpa using h.2)
      (by simpa only [PeriodicIVP.flow.initial] using hx)).1
    simpa only [zero_add] using b.le
  obtain ⟨law, paid⟩ := dissipation a ht pre
  have nn : 0 ≤ flowAction a T :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  linarith only [law, paid, nn]

/-- At any attained time A(1 − X₀/2) ≤ X₀². -/
theorem small_action (a : State) (hx : minusOne a.val < 1) {T : ℝ}
    (ht : T ∈ (flowPrefix a).attained) :
    flowAction a T * (1 - minusOne a.val/2) ≤ minusOne a.val ^ 2 := by
  obtain ⟨law, paid⟩ := dissipation a ht (fun _ h => small_nonincreasing a hx h)
  have h := (le_add_of_nonneg_left (minusOne_nonneg _)).trans law
  linarith only [paid.trans (mul_le_mul_of_nonneg_left h (minusOne_nonneg _))]

theorem quadratic_tail (a : State) (hx : minusOne a.val ≤ 1/3) :
    1 - observable a ≤ 2 * minusOne a.val ^ 2 := by
  rw [sub_le_comm]
  apply lower_bound (flowPrefix a)
  intro T ht
  have nn : 0 ≤ flowAction a T :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  have est := small_action a (hx.trans_lt (by norm_num)) ht
  have k : (1:ℝ)/2 ≤ 1 - minusOne a.val/2 := by linarith only [hx]
  change _ ≤ Real.exp (-flowAction a T)
  linarith only [est, mul_le_mul_of_nonneg_left k nn, Real.add_one_le_exp (-flowAction a T)]

end
end APulso
