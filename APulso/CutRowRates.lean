import APulso.CutRowBound

/-! Uniform bounds on single rows under an upper bound on the scaled slope.
The energy and work rates gain two inverse powers of the frequency,
and the work of the prescribed force gains seven. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open TerminalRows Filter Set
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T C : ℝ}

/-- One constant for the entire run, including the initial date.
The vector in the speed estimate is the right derivative in the arc law. -/
structure RowBounds (u g : ℝ → State) (s T C : ℝ) : Prop where
  pos : 0 < C
  amplitude : ∀ t ∈ Ico s T, ∀ p, length p ^ 2 * ‖(u t).val p‖ ≤ C
  nonlinear : ∀ t ∈ Ico s T, ∀ p, ‖bilinear (u t).val (u t).val p‖ ≤ C
  speed : ∀ t ∈ Ico s T, ∀ p, ‖vectorField 1 (u t).val p + (g t).val p‖ ≤ C
  work : ∀ t ∈ Ico s T, ∀ p, length p ^ 2 * |LineWork.work (u t) p| ≤ C
  growth : ∀ t ∈ Ico s T, ∀ p, length p ^ 2 * |rowRate u g t p| ≤ C
  force : ∀ t ∈ Ico s T, ∀ p, length p ^ 7 * |2 * inner ℝ ((u t).val p) ((g t).val p)| ≤ C

private theorem pairing {x y : CVec} {a b A B : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b)
    (ha : a * ‖x‖ ≤ A) (hb : b * ‖y‖ ≤ B) :
    a * b * |2 * inner ℝ x y| ≤ 2*A*B := by
  rw [abs_mul,abs_of_pos zero_lt_two]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm x y) zero_le_two) (mul_nonneg an bn)) ?_
  rw [show a*b*(2*(‖x‖*‖y‖)) = 2*(a*‖x‖)*(b*‖y‖) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha zero_le_two) hb
    (mul_nonneg bn (norm_nonneg _)) (mul_nonneg zero_le_two
      ((mul_nonneg an (norm_nonneg _)).trans ha))

theorem row_rates_of_bounds (run : Run u g s T) {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (amp : ∀ t ∈ Ico s T, ∀ p, length p ^ 2 * ‖(u t).val p‖ ≤ A)
    (source : ∀ t ∈ Ico s T, ∀ p, ‖bilinear (u t).val (u t).val p‖ ≤ B) :
    ∃ C, RowBounds u g s T C := by
  obtain ⟨G,bound⟩ := isCompact_Icc.bddAbove_image run.force.norm
  have gn : 0 ≤ G := (norm_nonneg _).trans
    (bound (mem_image_of_mem _ (left_mem_Icc.mpr run.lt.le)))
  have f (t) (ht : t ∈ Ico s T) (p : Lattice) : length p ^ 5 * ‖(g t).val p‖ ≤ G := by
    have a : ‖length p ^ 5 • (g t).val p‖ ≤ ‖hilbert5 (g t)‖ :=
      lp.norm_apply_le_norm (by norm_num) (hilbert5 (g t)) p
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (show 0 ≤ length p from norm_nonneg _) 5)] at a
    exact a.trans (bound (mem_image_of_mem _ (Ico_subset_Icc_self ht)))
  let D := A+B+G
  have speed (t) (ht : t ∈ Ico s T) (p : Lattice) :
      ‖vectorField 1 (u t).val p + (g t).val p‖ ≤ D := by
    rw [vectorField,one_smul,PeriodicStability.laplacian]
    refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add ?_ (source t ht p))) ?_)
    · rw [norm_smul,norm_neg,Real.norm_of_nonneg (sq_nonneg _)]
      exact amp t ht p
    · by_cases z : p = 0
      · simpa [z,(g t).property.1.1] using gn
      exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (frequency_gap z))).trans (f t ht p)
  have bd : B ≤ D := by unfold D; linarith
  have gd : G ≤ D := by unfold D; linarith
  have dn : 0 < D := hb.trans_le bd
  have c : D ≤ D + 2*A*D := le_add_of_nonneg_right (by positivity)
  have pay : 2*A*D ≤ D + 2*A*D := le_add_of_nonneg_left dn.le
  refine ⟨D + 2*A*D,by positivity,fun t ht p => (amp t ht p).trans
    ((show A ≤ D by unfold D; linarith).trans c),
    fun t ht p => (source t ht p).trans (bd.trans c),
    fun t ht p => (speed t ht p).trans c,?_,?_,?_⟩
  · intro t ht p
    have w := pairing (sq_nonneg _) zero_le_one (amp t ht p)
      (show 1 * ‖bilinear (u t).val (u t).val p‖ ≤ D by rw [one_mul]; exact (source t ht p).trans bd)
    rw [mul_one] at w
    exact w.trans pay
  · intro t ht p
    have e := pairing (sq_nonneg _) zero_le_one (amp t ht p)
      (show 1 * ‖vectorField 1 (u t).val p + (g t).val p‖ ≤ D by rw [one_mul]; exact speed t ht p)
    rw [mul_one] at e
    exact e.trans pay
  · intro t ht p
    rw [show 7 = 2+5 by decide, pow_add]
    exact (pairing (sq_nonneg _) (pow_nonneg (show 0 ≤ length p from norm_nonneg _) 5)
      (amp t ht p) ((f t ht p).trans gd)).trans pay

theorem row_rates_of_slope (run : Run u g s T) {M : ℝ}
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M) :
    ∃ C, RowBounds u g s T C := by
  obtain ⟨A,ha,amp⟩ := row_bound_of_slope run upper
  obtain ⟨B,hb,src⟩ := row_source_of_slope run upper
  exact row_rates_of_bounds run ha hb amp src

/-- Uniform in the key, including when one of the two dates is the start. -/
theorem RowBounds.increment (b : RowBounds u g s T C) (run : Run u g s T)
    {x y : ℝ} (sx : s ≤ x) (xy : x ≤ y) (yt : y < T) (p : Lattice) :
    ‖(u y).val p - (u x).val p‖ ≤ C * (y-x) := by
  have a := (run.arc y ⟨sx.trans xy,yt⟩).restrict sx le_rfl
  exact norm_image_sub_le_of_norm_deriv_right_le_segment (OutputMass.row_cont a.regular p)
    (fun v hv => a.equation v hv p)
    (fun v hv => b.speed v ⟨sx.trans hv.1,hv.2.trans yt⟩ p) y (right_mem_Icc.mpr xy)

end
end APulso.CutFlow
