import APulso.CutBalance

/-! Exhaust the Fourier rows after integrating the signed outward
work up to the terminal date. Only the forcing and heat terms need
an integrable bound uniform in the finite cut. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter MeasureTheory Set
open scoped Topology InnerProductSpace
noncomputable section

/-- The two weights in the force pairing cancel at every key. -/
theorem force_sum (v w : State) :
    HasSum (fun p => inner ℝ (v.val p) (w.val p)) (Arc.forceWork v w) := by
  have eq : inner ℂ (lowerOperator 2 (hilbert3 v)) (lowerOperator 4 (hilbert3 w)) =
      inner ℂ (RelayBalanceX.plain v) (RelayBalanceX.plain w) := by
    apply tsum_congr
    intro p
    change inner ℂ ((↑((length p ^ 2)⁻¹) : ℂ) • hilbert3 v p)
        ((↑((length p ^ 4)⁻¹) : ℂ) • hilbert3 w p) =
      inner ℂ ((↑((length p ^ 3)⁻¹) : ℂ) • hilbert3 v p)
        ((↑((length p ^ 3)⁻¹) : ℂ) • hilbert3 w p)
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, ← mul_inv, ← pow_add, show 4+2 = 3+3 by decide]
  rw [Arc.forceWork, eq]
  refine (Complex.hasSum_re (lp.summable_inner (𝕜 := ℂ)
    (RelayBalanceX.plain v) (RelayBalanceX.plain w)).hasSum).congr_fun ?_
  intro p
  rw [RelayBalanceX.plain_mode, RelayBalanceX.plain_mode]
  rfl

private theorem force_bound (v w : State) (F : Finset Lattice) :
    ‖∑ p ∈ F, inner ℝ (v.val p) (w.val p)‖ ≤ energy v + energy w := by
  have e (x : State) : (∑ p ∈ F, ‖x.val p‖^2) ≤ energy x :=
    ((LineSupply.energy_sum x).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq
      (LineSupply.energy_sum x).tsum_eq
  refine (norm_sum_le ..).trans (le_trans ?_ (add_le_add (e v) (e w)))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  exact (norm_inner_le_norm _ _).trans (by
    nlinarith only [sq_nonneg (‖v.val p‖ - ‖w.val p‖), sq_nonneg ‖v.val p‖, sq_nonneg ‖w.val p‖])

variable {u g : ℝ → State} {s T : ℝ}

private theorem force_limit (h : Run u g s T) :
    Tendsto (fun F : Finset Lattice =>
      ∫ q in s..T, ∑ p ∈ F, inner ℝ ((u q).val p) ((g q).val p)) atTop
      (𝓝 (∫ q in s..T, Arc.forceWork (u q) (g q))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun q => energy (u q) + energy (g q))
  · exact Eventually.of_forall fun F =>
      (force_integrable h ⟨le_rfl,h.lt⟩ F).aestronglyMeasurable_restrict_uIoc
  · exact Eventually.of_forall fun F => ae_of_all _ fun q _ => force_bound _ _ F
  · simpa only [add_neg_cancel, zero_mul, zero_add] using LineWork.allowance_integrable h (-2)
  · exact ae_of_all _ fun _ _ => force_sum _ _

/-- Exhaust the rows after integrating the squared slope. -/
theorem heat_limit (h : Run u g s T) :
    Tendsto (fun F : Finset Lattice =>
      ∫ q in s..T, ∑ p ∈ F, profile 1 (u q).val p ^ 2) atTop
      (𝓝 (∫ q in s..T, Brocot.slopeSize (u q))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun q => Brocot.slopeSize (u q))
  · exact Eventually.of_forall fun F =>
      (heat_integrable h ⟨le_rfl,h.lt⟩ F).aestronglyMeasurable_restrict_uIoc
  · refine Eventually.of_forall fun F => ae_of_all _ fun q _ => ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have a := Brocot.squares (u q) 1 (by decide)
    exact (a.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq a.tsum_eq
  · exact h.slope_integrable
  · exact ae_of_all _ fun q _ => Brocot.squares (u q) 1 (by decide)

/-- Keep the starting date fixed while exhausting all finite cuts.
The value of the limit is independent of the attained date used. -/
theorem restart (h : Run u g s T) {r : ℝ} (hr : r ∈ Ico s T) :
    Tendsto (fun F : Finset Lattice => ∫ q in r..T, out (u q) F) atTop
      (𝓝 (TerminalMass.gap u g s T)) := by
  have tail : Run u g r T :=
    ⟨hr.2, h.force.mono (Icc_subset_Icc_left hr.1),
      fun t ht => (h.arc t ⟨hr.1.trans ht.1, ht.2⟩).restrict hr.1 le_rfl⟩
  have start : Tendsto (fun F : Finset Lattice => ∑ p ∈ F, ‖(u r).val p‖ ^ 2)
      atTop (𝓝 (energy (u r))) := LineSupply.energy_sum _
  have finish : Tendsto (fun F : Finset Lattice => ∑ p ∈ F, ‖trace u T p‖ ^ 2)
      atTop (𝓝 (TerminalMass.mass (trace u T))) := LineDefect.trace_sum h
  have force := (force_limit tail).const_mul 2
  have heat := (heat_limit tail).const_mul 2
  have eq := h.gap_congr tail EventuallyEq.rfl
  rw [← eq, TerminalMass.gap, TerminalMass.closing, sub_right_comm]
  rw [add_sub_right_comm]
  refine (((start.sub finish).add force).sub heat).congr' ?_
  exact Eventually.of_forall fun F => (balance h hr F).symm

/-- The signed integrated work of the individual rows is summable.
The absolute value here may be taken after time integration. -/
theorem rows (h : Run u g s T) {r : ℝ} (hr : r ∈ Ico s T) :
    HasSum (fun p => ∫ q in r..T, out (u q) {p}) (TerminalMass.gap u g s T) := by
  change Tendsto (fun F : Finset Lattice => ∑ p ∈ F, ∫ q in r..T, out (u q) {p}) _ _
  refine (restart h hr).congr' (Eventually.of_forall fun F => ?_)
  have each (p) (_ : p ∈ F) : IntervalIntegrable (fun q => out (u q) {p}) volume r T :=
    integrable h hr {p}
  simpa only [out, Finset.sum_singleton, Finset.sum_neg_distrib] using
    intervalIntegral.integral_finsetSum each

end
end APulso.CutFlow
