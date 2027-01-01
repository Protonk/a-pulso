import APulso.CutThreshold
import APulso.CutGap

/-! A lower bound on the scaled squared slope gives a proportional
lower bound on the scaled matched rate at arbitrarily late dates.
If the former tends to infinity, the latter has infinite upper limit
even when the deleted rows change with the date. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

/-- Write ρ = √(T-t). For R ≥ 0 one finite set witnesses the bound
after any deletion of at most ⌊R/ρ⌋ rows. The right derivative of
the drop in ρ gives half the coefficient c/16000 of the peak bound. -/
theorem matched_bound_of_slope (h : Run u g s T) {c : ℝ} (hc : 0 < c)
    (high : ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t))
    (hr : r ∈ Ico s T) (R : ℝ) :
    ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
      ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R →
        c/32000 ≤ Real.sqrt (T-t) * ∑ p ∈ F \ H, matched u g r t p := by
  refine (joint_bound_of_slope h hc high r hr R).mono ?_
  rintro t ⟨rt,lt,F,all⟩
  refine ⟨rt,lt,F,fun H budget => ?_⟩
  have pos := Real.sqrt_pos.mpr (sub_pos.mpr lt)
  have bound := (all H budget).2
  linarith only [(div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (T-t))).mp bound]

/-- Choose the target B and the deletion allowance before finding the
middle date. Large readings need only recur arbitrarily late. -/
theorem matched_large (h : Run u g s T)
    (high : Tendsto (fun t => Real.sqrt (T-t) * Brocot.slopeSize (u t)) (𝓝[<] T) atTop)
    (hr : r ∈ Ico s T) (R : ℝ) {B : ℝ} (hb : 0 < B) :
    ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
      ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R →
        B ≤ Real.sqrt (T-t) * ∑ p ∈ F \ H, matched u g r t p := by
  have lower := high.eventually (eventually_ge_atTop (B*32000))
  simpa only [mul_div_cancel_right₀ B (by norm_num : (32000:ℝ) ≠ 0)] using
    matched_bound_of_slope h (by positivity) lower hr R

/-- The sum over the rows of H is taken at the same date as the full
series. H may include the largest readings at that date. -/
theorem matched_limsup_top_after_deletions (h : Run u g s T)
    (high : Tendsto (fun t => Real.sqrt (T-t) * Brocot.slopeSize (u t)) (𝓝[<] T) atTop)
    (hr : r ∈ Ico s T) (H : ℝ → Finset Lattice) {R : ℝ}
    (budget : ∀ᶠ t in 𝓝[<] T, (H t).card * Real.sqrt (T-t) ≤ R) :
    limsup (fun t => ((Real.sqrt (T-t) *
      (matchedRate u g r t - ∑ p ∈ H t, matched u g r t p) : ℝ) : EReal)) (𝓝[<] T) = ⊤ := by
  apply (EReal.eq_top_iff_forall_lt _).mpr
  intro y
  have lt : y < |y|+1 := (le_abs_self y).trans_lt (lt_add_one _)
  refine (EReal.coe_lt_coe_iff.mpr lt).trans_le (le_limsup_of_frequently_le ?_)
  refine ((matched_large h high hr R (B := |y|+1) (by positivity)).and_eventually budget).mono ?_
  rintro t ⟨⟨_,_,F,all⟩,pay⟩
  apply EReal.coe_le_coe_iff.mpr
  refine (all (H t) pay).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [le_sub_iff_add_le, ← Finset.sum_union Finset.sdiff_disjoint]
  exact (matched_summable u g r t).sum_le_tsum _ (fun _ _ => matched_nn ..)

/-- Positive terminal energy loss alone forces this same conclusion. -/
theorem matched_limsup_top_of_gap (h : Run u g s T) (gap : 0 < TerminalMass.gap u g s T)
    (hr : r ∈ Ico s T) (H : ℝ → Finset Lattice) {R : ℝ}
    (budget : ∀ᶠ t in 𝓝[<] T, (H t).card * Real.sqrt (T-t) ≤ R) :
    limsup (fun t => ((Real.sqrt (T-t) *
      (matchedRate u g r t - ∑ p ∈ H t, matched u g r t p) : ℝ) : EReal)) (𝓝[<] T) = ⊤ :=
  matched_limsup_top_after_deletions h (scaled_slope_of_gap h gap) hr H budget

theorem matched_limsup_top (h : Run u g s T)
    (high : Tendsto (fun t => Real.sqrt (T-t) * Brocot.slopeSize (u t)) (𝓝[<] T) atTop)
    (hr : r ∈ Ico s T) :
    limsup (fun t => ((Real.sqrt (T-t) * matchedRate u g r t : ℝ) : EReal)) (𝓝[<] T) = ⊤ := by
  simpa using matched_limsup_top_after_deletions h high hr (fun _ => ∅) (R := 0)
    (Eventually.of_forall fun _ => by simp)

end
end APulso.CutFlow
