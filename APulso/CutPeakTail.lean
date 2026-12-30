import APulso.CutPeakSum

/-! Hold the middle date fixed and vary the last one. A single finite
list suffices for every later date, even for an arbitrarily short wait. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set MeasureTheory
noncomputable section

variable {u g : ℝ → State} {s T r t b : ℝ}

theorem peakRow_speed (h : Run u g s T) (ht : t ∈ Ico s T) (hb : b ∈ Icc t T)
    (r : ℝ) (p : Lattice) :
    peakRow u r t b p ≤ lossSpeed u g s t T p * (b-t) := by
  have bound := loss_increment h ht (left_mem_Icc.mpr ht.2.le) hb p
  rw [show loss u t t p = 0 by simp [loss], sub_zero, abs_of_nonneg (loss_nn ..),
    abs_of_nonneg (sub_nonneg.mpr hb.1)] at bound
  exact (peakRow_le ..).trans bound

/-- The omitted rows cost at most δ per unit duration, uniformly over
later attained endpoints. The finite set may depend on the middle date. -/
theorem peak_approx (h : Run u g s T) (hr : r ∈ Ico s T) (rt : r < t) (ht : t < T)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ F : Finset Lattice, ∀ b, t < b → b < T →
      peak u r t b ≤ (∑ p ∈ F, peakRow u r t b p) + δ * (b-t) := by
  have st : t ∈ Ico s T := ⟨hr.1.trans rt.le,ht⟩
  have sp := (lossSpeed_summable h st).hasSum
  obtain ⟨F,hF⟩ := (sp.eventually_const_lt (sub_lt_self _ pos)).exists
  refine ⟨F, fun b tb bt => ?_⟩
  have diff := (sp.mul_right (b-t)).sub (peak_sum h st.1 tb bt r)
  have part := (diff.summable.sum_le_tsum F
    (fun p _ => sub_nonneg.mpr (peakRow_speed h st ⟨tb.le,bt.le⟩ r p))).trans_eq diff.tsum_eq
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at part
  linarith only [part, mul_le_mul_of_nonneg_right hF.le (sub_nonneg.mpr tb.le)]

/-- A fixed list is uniformly cheap even when the middle date varies. -/
theorem peak_fixed (h : Run u g s T) (H : Finset Lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r t b, s ≤ t → t < b → b < T →
      (∑ p ∈ H, peakRow u r t b p) ≤ C * (b-t) := by
  let M := RelayLate.reserve (u s) g s T
  have nn : 0 ≤ M := (energy_nn _).trans (h.energy_le (left_mem_Ico.mpr h.lt))
  let c (p : Lattice) := 2 * (Real.sqrt M * (length p * M))
  have pos (p) : 0 ≤ c p :=
    mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) nn))
  refine ⟨∑ p ∈ H, c p, Finset.sum_nonneg fun p _ => pos p, fun r t b st tb bt => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => (peakRow_le ..).trans ?_
  apply max_le _ (mul_nonneg (pos p) (sub_nonneg.mpr tb.le))
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr tb.le)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le tb.le]
  intro q hq
  have sq : q ∈ Ico s T := ⟨st.trans hq.1.le,hq.2.trans_lt bt⟩
  rw [out, Finset.sum_singleton, norm_neg, LineWork.work, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul (h.row sq p) ((Trip.nonlinear _ _).trans
      (mul_le_mul_of_nonneg_left (h.energy_le sq) (norm_nonneg _)))
      (norm_nonneg _) (Real.sqrt_nonneg _))) zero_le_two

end
end APulso.CutFlow
