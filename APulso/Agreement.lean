import APulso.OddPair

/-! The difference from a half turn keeps the odd rows. After removing
the diagonal term and the given source, their rates are first differences
of the even rows, multiplied by the horizontal coefficient. -/

namespace APulso.Agreement
open Filter Finset
open scoped Topology
noncomputable section

/-- The transfer into row 2k+1, with e k the rotated coefficient at 2k. -/
def transfer (d : ℝ) (e : ℕ → ℝ) (k : ℕ) : ℝ := d * (e k - e (k+1))

theorem partial_sum (d : ℝ) (e : ℕ → ℝ) (k N : ℕ) :
    ∑ i ∈ range N, transfer d e (k+i) = d * (e k - e (k+N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, transfer, ← Nat.add_assoc]
    ring

/-- Decay fixes the constant of summation. This inversion does not
require absolute summability of the rates. -/
theorem recover {d : ℝ} (hd : d ≠ 0) {e : ℕ → ℝ} (decay : Tendsto e atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun N => (∑ i ∈ range N, transfer d e (k+i)) / d) atTop (𝓝 (e k)) := by
  have late : Tendsto (fun N : ℕ => k+N) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id
  simp only [partial_sum, mul_div_cancel_left₀ _ hd]
  simpa only [Function.comp_def, sub_zero] using
    (tendsto_const_nhds (x := e k)).sub (decay.comp late)

/-- Two common parts give the same rates on the odd rows just when they
agree, except in the absence of horizontal transport. -/
theorem transfer_eq_iff (d : ℝ) {e f : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 0)) :
    transfer d e = transfer d f ↔ d = 0 ∨ e = f := by
  refine ⟨fun h => or_iff_not_imp_left.mpr fun hd => ?_, ?_⟩
  · funext k
    have a := recover hd he k
    rw [h] at a
    exact tendsto_nhds_unique a (recover hd hf k)
  · rintro (rfl | rfl)
    · simp [funext_iff, transfer]
    · rfl

end
end APulso.Agreement
