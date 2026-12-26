import APulso.SmallTail

/-! A small isolated kick can be evolved to a uniformly bounded Wiener
mass at a short time. We choose a time at which translating the original
coast by the evolved kick is inexpensive. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set MeasureTheory

/-- The self-comparison and the small-data action bound give a uniform
budget for the time integral of the first Wiener moment. -/
theorem small_dissipation (d : State) (hd : minusOne d.val ≤ 1/3) {T : ℝ}
    (ht : T ∈ (flowPrefix d).attained) :
    (∫ s in 0..T, plusOne (PeriodicIVP.flow.value d s).val) ≤ 2/3 := by
  have live : before (PeriodicIVP.flow.limit d) (0 + T) := by simpa using ht.2
  have small : minusOne (PeriodicIVP.flow.value d 0).val < 1 := by
    rw [PeriodicIVP.flow.initial]
    exact hd.trans_lt (by norm_num)
  have bound := (small_tail d (b := 0) le_rfl ht.1 live small).2
  simp only [zero_add, PeriodicIVP.flow.initial, flowDensity] at bound
  have law := self_integrated d (b := 0) le_rfl ht.1 live
  simp only [zero_add, PeriodicIVP.flow.initial, intervalIntegral.integral_div] at law
  linarith only [law, bound, hd, minusOne_nonneg (PeriodicIVP.flow.value d T).val]

/-- On this logarithmic interval the integral of ξ/s is one. -/
private theorem time_of_integral_lt_one {ξ Δ : ℝ} (hx : 0 < ξ) (hΔ : 0 < Δ)
    {Z : ℝ → ℝ} (cont : ContinuousOn Z (Icc 0 Δ)) (pos : ∀ s, 0 ≤ Z s)
    (budget : (∫ s in 0..Δ, Z s) < 1) :
    ∃ s ∈ Icc (Δ / Real.exp (ξ⁻¹)) Δ, s * Z s ≤ ξ := by
  let a := Δ / Real.exp (ξ⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have order : a ≤ Δ :=
    div_le_self hΔ.le (Real.one_le_exp_iff.mpr (by positivity))
  have cost : (∫ s in a..Δ, ξ * s⁻¹) = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hΔ,
      show Δ / a = Real.exp (ξ⁻¹) by unfold a; field_simp, Real.log_exp, mul_inv_cancel₀ hx.ne']
  have ci : ContinuousOn (fun s => ξ * s⁻¹) (Icc a Δ) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun _ hs => (ha.trans_le hs.1).ne')
  by_contra! too_large
  apply budget.not_ge
  rw [← cost]
  apply le_trans _ (intervalIntegral.integral_mono_interval ha.le order le_rfl
    (Filter.Eventually.of_forall pos) (cont.intervalIntegrable_of_Icc hΔ.le))
  apply intervalIntegral.integral_mono_on order (ci.intervalIntegrable_of_Icc order)
    ((cont.mono (Icc_subset_Icc_left ha.le)).intervalIntegrable_of_Icc order)
  intro s hs
  rw [← div_eq_mul_inv, div_le_iff₀ (ha.trans_le hs.1), mul_comm]
  exact (too_large s hs).le

/-- With a = Δ exp(−1/ξ), the bound K = √(ξ/a) works for every isolated
kick in the small ball. Its time s in [a, Δ] may depend on the kick.
Both the first moment and the squared Wiener mass are then at most ξ/s. -/
theorem regularizing_time {ξ Δ : ℝ} (hx : 0 < ξ) (hΔ : 0 < Δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : State, minusOne d.val ≤ 1/3 →
      ∃ s : ℝ, 0 < s ∧ s ≤ Δ ∧ s ∈ (flowPrefix d).attained ∧
        wiener (PeriodicIVP.flow.value d s).val ≤ K ∧
        s * plusOne (PeriodicIVP.flow.value d s).val ≤ ξ ∧
        s * wiener (PeriodicIVP.flow.value d s).val ^ 2 ≤ ξ := by
  let a := Δ / Real.exp (ξ⁻¹)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨Real.sqrt (ξ / a), by positivity, fun d hd => ?_⟩
  have small : minusOne d.val < 1 := hd.trans_lt (by norm_num)
  have positive := pos_of_small_entry d (flowPrefix d).zero_mem
    (by simpa only [PeriodicIVP.flow.initial] using small)
  have live : ∀ s, 0 ≤ s → s ∈ (flowPrefix d).attained :=
    (exactWeight d).global_of_pos positive
  have atΔ := live Δ hΔ.le
  let Z (s : ℝ) := plusOne (PeriodicIVP.flow.value d s).val
  have cont : ContinuousOn Z (Icc 0 Δ) := by
    simpa only [zero_add] using
      (self_masses d (b := 0) le_rfl hΔ.le (by simpa using atΔ.2)).2.2
  have pos (s : ℝ) : 0 ≤ Z s :=
    tsum_nonneg fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  obtain ⟨s, hs, cost⟩ := time_of_integral_lt_one hx hΔ cont pos
    ((small_dissipation d hd atΔ).trans_lt (by norm_num))
  have st := ha.trans_le hs.1
  have reached := live s st.le
  have interp := (wiener_interpolation (PeriodicIVP.flow.value d s)).trans
    (mul_le_of_le_one_left (pos s) ((small_nonincreasing d small reached).trans small.le))
  have sq := (mul_le_mul_of_nonneg_left interp st.le).trans cost
  refine ⟨s, st, hs.2, reached, Real.le_sqrt_of_sq_le ?_, cost, sq⟩
  rw [le_div_iff₀ ha, mul_comm]
  exact (mul_le_mul_of_nonneg_right hs.1 (sq_nonneg _)).trans sq

end APulso
