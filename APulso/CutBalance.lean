import APulso.CutFlow

/-! Integrate the signed work through a fixed finite cut before
exhausting the lattice. Only attained dates enter the row equations.
The closing energy in the cut is computed from the left trace. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {u g : ℝ → State} {s T r t : ℝ}

private theorem sum_bounded (rt : r < T) (F : Finset Lattice) (f : Lattice → ℝ → ℝ)
    (cont : ∀ p, ContinuousOn (f p) (Ioo r T))
    (cap : ∀ p, ∃ B : ℝ, ∀ q ∈ Ioo r T, ‖f p q‖ ≤ B) :
    IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume r T := by
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume r T := by
    obtain ⟨B,hB⟩ := cap p
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le rt.le]
    have c : IntegrableOn (fun _ => B) (Ioo r T) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le rt.le).mp intervalIntegrable_const
    refine Integrable.mono' c ((cont p).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq using hB q hq
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each

private theorem row_cont (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    ContinuousOn (fun q => (u q).val p) (Ioo r T) := by
  intro q hq
  obtain ⟨t,qt,ht⟩ := exists_between hq.2
  have a := h.arc t ⟨hr.1.trans (hq.1.trans qt).le,ht⟩
  exact ((OutputMass.row_cont a.regular p).continuousAt
    (Icc_mem_nhds (hr.1.trans_lt hq.1) qt)).continuousWithinAt

theorem integrable (h : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    IntervalIntegrable (fun q => out (u q) F) volume r T := by
  refine (sum_bounded hr.2 F (fun p q => LineWork.work (u q) p) ?_ ?_).neg
  · intro p q hq
    obtain ⟨t,qt,ht⟩ := exists_between hq.2
    have a := h.arc t ⟨hr.1.trans (hq.1.trans qt).le,ht⟩
    have c := ((OutputMass.row_cont a.regular p).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont a p)).const_mul 2
    exact (c.continuousAt (Icc_mem_nhds (hr.1.trans_lt hq.1) qt)).continuousWithinAt
  intro p
  let M := RelayLate.reserve (u s) g s T
  refine ⟨2 * (Real.sqrt M * (length p * M)), fun q hq => ?_⟩
  have sq : q ∈ Ico s T := ⟨hr.1.trans hq.1.le,hq.2⟩
  rw [LineWork.work, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul (h.row sq p) ((Trip.nonlinear _ _).trans
      (mul_le_mul_of_nonneg_left (h.energy_le sq) (norm_nonneg _)))
      (norm_nonneg _) (Real.sqrt_nonneg _))) zero_le_two

theorem force_integrable (h : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    IntervalIntegrable (fun q => ∑ p ∈ F, inner ℝ ((u q).val p) ((g q).val p)) volume r T := by
  refine sum_bounded hr.2 F (fun p q => inner ℝ ((u q).val p) ((g q).val p)) ?_ ?_
  · exact fun p => (row_cont h hr p).inner ((OutputMass.row_cont h.force3 p).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hr.1)))
  intro p
  obtain ⟨B,cap⟩ := isCompact_Icc.bddAbove_image (OutputMass.row_cont h.force3 p).norm
  refine ⟨Real.sqrt (RelayLate.reserve (u s) g s T) * B, fun q hq => ?_⟩
  have sq : q ∈ Ico s T := ⟨hr.1.trans hq.1.le,hq.2⟩
  exact (norm_inner_le_norm ..).trans (mul_le_mul (h.row sq p)
    (cap (mem_image_of_mem _ (Ico_subset_Icc_self sq))) (norm_nonneg _) (Real.sqrt_nonneg _))

theorem heat_integrable (h : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    IntervalIntegrable (fun q => ∑ p ∈ F, profile 1 (u q).val p ^ 2) volume r T := by
  refine sum_bounded hr.2 F (fun p q => profile 1 (u q).val p ^ 2) ?_ ?_
  · exact fun p => ((row_cont h hr p).norm.const_mul (length p ^ 1)).pow 2
  intro p
  refine ⟨(length p * Real.sqrt (RelayLate.reserve (u s) g s T)) ^ 2, fun q hq => ?_⟩
  have sq : q ∈ Ico s T := ⟨hr.1.trans hq.1.le,hq.2⟩
  rw [Real.norm_of_nonneg (sq_nonneg _), profile, pow_one]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h.row sq p) (norm_nonneg _)) 2

private theorem rate (arc : Arc u (fun q => (g q).val) r t) (F : Finset Lattice)
    {q : ℝ} (hq : q ∈ Ioo r t) :
    HasDerivWithinAt (fun y => ∑ p ∈ F, ‖(u y).val p‖^2)
      (-out (u q) F + 2 * (∑ p ∈ F, inner ℝ ((u q).val p) ((g q).val p))
        - 2 * ∑ p ∈ F, profile 1 (u q).val p ^ 2) (Ioi q) q := by
  let a (p : Lattice) (y : ℝ) := ‖(u y).val p‖^2
  let d (p : Lattice) := LineWork.work (u q) p + 2 * inner ℝ ((u q).val p) ((g q).val p)
    - 2 * profile 1 (u q).val p ^ 2
  have each (p : Lattice) (_ : p ∈ F) : HasDerivWithinAt (a p) (d p) (Ioi q) q := by
    apply (arc.equation q ⟨hq.1.le,hq.2⟩ p).norm_sq.Ioi_of_Ici.congr_deriv
    simp only [vectorField, one_smul, PeriodicStability.laplacian, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, d, LineWork.work, profile, pow_one]
    ring
  apply (HasDerivWithinAt.fun_sum each).congr_deriv
  simp only [d, out, neg_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The time integral ends at T. The row equations are used only
on closed prefixes, and each closing row comes from its left limit. -/
theorem balance (h : Run u g s T) (hr : r ∈ Ico s T) (F : Finset Lattice) :
    (∫ q in r..T, out (u q) F) =
      (∑ p ∈ F, ‖(u r).val p‖^2) - (∑ p ∈ F, ‖trace u T p‖^2) +
      2 * (∫ q in r..T, ∑ p ∈ F, inner ℝ ((u q).val p) ((g q).val p)) -
      2 * (∫ q in r..T, ∑ p ∈ F, profile 1 (u q).val p ^ 2) := by
  let f (q : ℝ) := -out (u q) F + 2 * (∑ p ∈ F, inner ℝ ((u q).val p) ((g q).val p))
    - 2 * ∑ p ∈ F, profile 1 (u q).val p ^ 2
  have io : IntervalIntegrable (fun q => -out (u q) F) volume r T :=
    (integrable h hr F).neg
  have ig := (force_integrable h hr F).const_mul 2
  have iy := (heat_integrable h hr F).const_mul 2
  have int : IntervalIntegrable f volume r T := (io.add ig).sub iy
  have prim : Tendsto (fun t => ∫ q in r..t, f q) (𝓝[<] T) (𝓝 (∫ q in r..T, f q)) := by
    have c := intervalIntegral.continuousOn_primitive_interval' int left_mem_uIcc
    rw [uIcc_of_le hr.2.le] at c
    exact (c T (right_mem_Icc.mpr hr.2.le)).mono_left
      (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hr.2))
  have rows : Tendsto (fun t => ∑ p ∈ F, ‖(u t).val p‖^2) (𝓝[<] T)
      (𝓝 (∑ p ∈ F, ‖trace u T p‖^2)) :=
    tendsto_finsetSum F fun p _ => (h.tendsto p).norm.pow 2
  have eq : (∫ q in r..T, f q) = (∑ p ∈ F, ‖trace u T p‖^2) -
      (∑ p ∈ F, ‖(u r).val p‖^2) := by
    refine tendsto_nhds_unique prim ((rows.sub_const _).congr' ?_)
    filter_upwards [Ico_mem_nhdsLT hr.2] with t ht
    have arc := (h.arc t ⟨hr.1.trans ht.1,ht.2⟩).restrict hr.1 le_rfl
    have part : IntervalIntegrable f volume r t := int.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hr.2.le]
      exact Icc_subset_Icc_right ht.2.le)
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (continuousOn_finsetSum F fun p _ => (OutputMass.row_cont arc.regular p).norm.pow 2)
      (fun _ hq => rate arc F hq) part).symm
  unfold f at eq
  rw [intervalIntegral.integral_sub (io.add ig) iy,
    intervalIntegral.integral_add io ig, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at eq
  linarith only [eq]

end
end APulso.CutFlow
