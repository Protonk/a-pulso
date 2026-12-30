import APulso.TerminalRows
import APulso.TerminalJoin

/-! A common bound on the L² norm of the Laplacian along the attained
prefixes suffices to join at T. This uses the action on each prefix
and makes no choice of an endpoint state. -/

namespace APulso.TerminalLaplacian
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
noncomputable section

/-- Fourier coefficients of the negative Laplacian. -/
def lap (v : State) : Hilbert := lowerOperator 1 (hilbert3 v)

theorem mode (v : State) (k : Lattice) : lap v k = length k ^ 2 • v.val k := by
  change (length k ^ 1)⁻¹ • (length k ^ 3 • v.val k) = _
  by_cases hk : k = 0
  · simp [hk, v.property.1.1]
  rw [pow_one, pow_succ', mul_smul]
  exact inv_smul_smul₀ (zero_lt_one.trans_le (frequency_gap hk)).ne' _

theorem size (v : State) : ‖lap v‖ = sizeAt 2 v.val :=
  weighted_norm _ (fun k => mode v k)

theorem wiener_le (v : State) : wiener v.val ≤ 8 * ‖lap v‖ := by
  rw [size]
  simpa only [wiener, profile, pow_zero, one_mul] using
    (OpeningWeight.sobolev_fourier 0 v.val v.property.1.1
      (lower_order v.property.1.1 (by decide) v.property.2)).2

variable {u g : ℝ → State} {s T t B : ℝ}

/-- A single strictly positive discount works for all attained dates. -/
theorem discount (h : TerminalRows.Run u g s T)
    (bound : ∀ r ∈ Ico s T, ‖lap (u r)‖ ≤ B) (ht : t ∈ Ico s T) :
    Real.exp (-((T-s) * (8*B)^2)) ≤ arcWeight u s t := by
  have cw := (path_masses (h.arc t ht).regular (fun x _ => (u x).property.1.1)
    (fun _ _ _ => rfl)).2.1.pow 2
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  calc
    _ ≤ ∫ _ in s..t, (8*B)^2 := by
      apply intervalIntegral.integral_mono_on ht.1 (cw.intervalIntegrable_of_Icc ht.1)
        intervalIntegrable_const
      intro r hr
      exact pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _)
        ((wiener_le _).trans (mul_le_mul_of_nonneg_left
          (bound r ⟨hr.1, hr.2.trans_lt ht.2⟩) (by norm_num))) 2
    _ ≤ (T-s) * (8*B)^2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2.le _) (sq_nonneg _)

/-- The force is bounded on the prescribed interval, including T.
The velocity is used only at dates strictly before T. -/
theorem h3_bound (h : TerminalRows.Run u g s T)
    (bound : ∀ r ∈ Ico s T, ‖lap (u r)‖ ≤ B) :
    ∃ K : ℝ, ∀ t ∈ Ico s T, ‖hilbert3 (u t)‖ ≤ K := by
  obtain ⟨F,upper⟩ := isCompact_Icc.bddAbove_image h.force3.norm
  have force (r : ℝ) (hr : r ∈ Icc s T) : ‖hilbert3 (g r)‖ ≤ F :=
    upper (mem_image_of_mem _ hr)
  have nn := (norm_nonneg _).trans (force s (left_mem_Icc.mpr h.lt.le))
  let m := Real.exp (-((T-s) * (8*B)^2))
  have hm : 0 < m := Real.exp_pos _
  refine ⟨(‖hilbert3 (u s)‖ + F*(T-s)) / m^32, fun t ht => ?_⟩
  have sub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right ht.2.le
  have pay := (h.arc t ht).h3_paid ht.1 (h.force.mono sub) (fun r hr => force r (sub hr))
  rw [le_div_iff₀ (pow_pos hm _), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (discount h bound ht) 32)
    (norm_nonneg _)).trans (pay.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) nn)))

theorem criterion (h : TerminalRows.Run u g s T) :
    TerminalJoin.Joins u g s T ↔ ∃ B : ℝ, ∀ t ∈ Ico s T, ‖lap (u t)‖ ≤ B := by
  constructor
  · rintro ⟨v,agree,arc⟩
    have cont := ((lowerOperator 1).continuous.comp_continuousOn arc.regular).norm
    obtain ⟨B,cap⟩ := isCompact_Icc.bddAbove_image cont
    refine ⟨B,fun t ht => ?_⟩
    rw [← agree ht]
    exact cap (mem_image_of_mem _ (Ico_subset_Icc_self ht))
  rintro ⟨B,bound⟩
  obtain ⟨K,cap⟩ := h3_bound h bound
  apply (TerminalJoin.criterion h.lt h.force h.arc).mpr
  refine ⟨K, fun r hr => ?_⟩
  obtain ⟨t,lo,hi⟩ := exists_between (max_lt h.lt hr)
  obtain ⟨st,rt⟩ := max_lt_iff.mp lo
  exact ⟨t,⟨st.le,hi⟩,rt,cap t ⟨st.le,hi⟩⟩

end
end APulso.TerminalLaplacian
