import APulso.TallyStrip

/-! A rise larger than the absolute forcing work certifies both
earlier tests. This also applies between observations in the two strips. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r x y t b σ : ℝ} {p : Lattice}

theorem rowError_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    IntervalIntegrable (fun q => |2 * inner ℝ ((u q).val p) ((g q).val p)|) volume r T := by
  simpa only [Finset.sum_singleton] using ((force_integrable run hr {p}).const_mul 2).abs

theorem rowError_nn (u g : ℝ → State) (h : r ≤ T) (p : Lattice) : 0 ≤ rowError u g r T p :=
  intervalIntegral.integral_nonneg h (fun _ _ => abs_nonneg _)

theorem rowError_part (run : Run u g s T) (hr : r ∈ Ico s T) (rx : r ≤ x)
    (xy : x ≤ y) (yt : y ≤ T) (p : Lattice) : rowError u g x y p ≤ rowError u g r T p :=
  intervalIntegral.integral_mono_interval rx xy yt
    (Eventually.of_forall fun _ => abs_nonneg _) (rowError_integrable run hr p)

theorem rowRate_eq (u g : ℝ → State) (q : ℝ) (p : Lattice) :
    rowRate u g q p = -2 * length p ^ 2 * ‖(u q).val p‖^2 + LineWork.work (u q) p
      + 2 * inner ℝ ((u q).val p) ((g q).val p) := by
  simp only [rowRate,vectorField,one_smul,PeriodicStability.laplacian,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,LineWork.work]
  ring

theorem rowRate_cont (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y) (yt : y < T)
    (p : Lattice) : ContinuousOn (fun q => rowRate u g q p) (Icc x y) := by
  have arc := (run.arc y ⟨sx.trans xy,yt⟩).restrict sx le_rfl
  have cg := run.force3.mono (Icc_subset_Icc sx yt.le)
  have c := OutputMass.row_cont arc.regular p
  simp only [rowRate,vectorField,one_smul,PeriodicStability.laplacian]
  exact (c.inner (𝕜 := ℝ) (((c.const_smul (-(length p)^2 : ℝ)).add
    (PairDuhamel.nonlinear_cont arc p)).add (OutputMass.row_cont cg p))).const_mul 2

theorem rowEnergy_cont (run : Run u g s T) (sx : s ≤ x) (yt : y < T)
    (p : Lattice) : ContinuousOn (fun q => ‖(u q).val p‖^2) (Icc x y) :=
  ((run.lipschitz p).continuousOn.mono
    (show Icc x y ⊆ Ico s T from fun _ h => ⟨sx.trans h.1,h.2.trans_lt yt⟩)).norm.pow 2

theorem rowRate_integral (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y) (yt : y < T)
    (p : Lattice) : (∫ q in x..y, rowRate u g q p) = ‖(u y).val p‖^2 - ‖(u x).val p‖^2 :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le xy (rowEnergy_cont run sx yt p)
    (fun _ hq => (rowRate_deriv run ⟨sx.trans hq.1.le,hq.2.trans yt⟩ p).Ioi_of_Ici)
    ((rowRate_cont run sx xy yt p).intervalIntegrable_of_Icc xy)

theorem row_out_le (run : Run u g s T) (hr : r ∈ Ico s T) (rx : r ≤ x)
    (xy : x ≤ y) (yt : y < T) (p : Lattice) :
    ‖(u y).val p‖^2 - ‖(u x).val p‖^2 + (∫ q in x..y, out (u q) {p}) ≤ rowError u g r T p := by
  have sub : uIcc x y ⊆ uIcc r T := by
    rw [uIcc_of_le xy,uIcc_of_le hr.2.le]
    exact Icc_subset_Icc rx yt.le
  have rate : IntervalIntegrable (fun q => rowRate u g q p) volume x y :=
    (rowRate_cont run (hr.1.trans rx) xy yt p).intervalIntegrable_of_Icc xy
  have work := (integrable run hr {p}).mono_set sub
  rw [← rowRate_integral run (hr.1.trans rx) xy yt p,← intervalIntegral.integral_add rate work]
  refine le_trans ?_ (rowError_part run hr rx xy yt.le p)
  apply intervalIntegral.integral_mono_on xy (rate.add work) ((rowError_integrable run hr p).mono_set sub)
  intro q _
  rw [rowRate_eq,out,Finset.sum_singleton]
  exact le_trans (by linarith only [mul_nonneg (sq_nonneg (length p)) (sq_nonneg ‖(u q).val p‖)])
    (le_abs_self _)

theorem row_gain_of_error (run : Run u g s T) (hr : r ∈ Ico s T) (rx : r ≤ x)
    (xy : x ≤ y) (yt : y < T) (rise : rowError u g r T p < ‖(u y).val p‖^2 - ‖(u x).val p‖^2) :
    0 < gain u x y p ∧ 0 < ‖(u y).val p‖^2 - ‖(u x).val p‖^2 := by
  refine ⟨lt_max_of_lt_left ?_,(rowError_nn u g hr.2.le p).trans_lt rise⟩
  linarith only [rise,row_out_le run hr rx xy yt p]

theorem strip_loss_end (run : Run u g s T) (hr : r ∈ Ico s T) (rt : r ≤ t)
    (tb : t ≤ b) (bt : b < T) (lost : 0 < loss u t b p) :
    ‖(u b).val p‖^2 + loss u t b p ≤ ‖(u t).val p‖^2 + rowError u g r T p := by
  have pos := (lt_max_iff.mp lost).resolve_right (lt_irrefl _)
  rw [loss,max_eq_left pos.le]
  linarith only [row_out_le run hr rt tb bt p]

theorem strip_loss_le (run : Run u g s T) (hr : r ∈ Ico s T) (rt : r ≤ t)
    (tb : t ≤ b) (bt : b < T) (small : σ ≤ 1/4) (lost : 0 < loss u t b p)
    (tiny : ‖(u r).val p‖^2 + rowError u g r T p ≤ σ/1000 * loss u t b p) :
    loss u t b p / 2 ≤ ‖(u t).val p‖^2 := by
  linarith only [strip_loss_end run hr rt tb bt lost, tiny, lost, sq_nonneg ‖(u r).val p‖,
    sq_nonneg ‖(u b).val p‖, mul_le_mul_of_nonneg_right small lost.le]

end
end APulso.CutFlow
