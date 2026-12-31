import APulso.CutRemainder
import APulso.RowSupremum

/-! How well does each late gain agree with the overlap? Use the change
in an old loss to allow a different date in every row. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set
noncomputable section

variable {u g : ℝ → State} {s T r t : ℝ}

/-- Even the sum of the separate supremum errors over [t,T] decays
linearly at a fixed start. Dates may differ between rows. -/
theorem workOverlap_uniform (h : Run u g s T) (hr : r ∈ Ico s T)
    (ht : t ∈ Icc r T) :
    RowSupremum.Bounds (fun (x : Icc t T) p =>
      |gain u x.val T p - rowOverlap u r x.val T p|)
      ((∑' p, lossSpeed u g s r T p) * (T-t)) := by
  have : Nonempty (Icc t T) := ⟨⟨t,le_rfl,ht.2⟩⟩
  rw [← tsum_mul_right]
  apply RowSupremum.bound ((lossSpeed_summable h hr).mul_right _) (fun _ _ => abs_nonneg _)
  intro x p
  have hx : x.val ∈ Icc r T := ⟨ht.1.trans x.property.1,x.property.2⟩
  rw [gain_sub_rowOverlap h hr hx, abs_sub_comm]
  have cap := loss_increment h hr hx (right_mem_Icc.mpr hr.2.le) p
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at cap
  exact cap.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left x.property.1 T)
    (lossSpeed_nn h hr p))

/-- The linear error survives taking absolute values separately at
every row. This uses the loss speeds of the motion at a fixed start. -/
theorem workOverlap_abs_bound (h : Run u g s T) (hr : r ∈ Ico s T)
    (ht : t ∈ Icc r T) :
    Summable (fun p => |gain u t T p - rowOverlap u r t T p|) ∧
    (∑' p, |gain u t T p - rowOverlap u r t T p|) ≤
      (∑' p, lossSpeed u g s r T p) * (T-t) :=
  (workOverlap_uniform h hr ht).select (fun _ => ⟨t,le_rfl,ht.2⟩)

/-- The linear estimate in §4.5 controls the difference A(t) − Ω. -/
theorem score_sub_workOverlap_bound (h : Run u g s T) (hr : r ∈ Ico s T)
    (ht : t ∈ Icc r T) :
    |score u t T - workOverlap u r t T| ≤ (∑' p, lossSpeed u g s r T p) * (T-t) := by
  have overlap : HasSum (rowOverlap u r t T) (workOverlap u r t T) :=
    SignedOverlap.hasSum_overlap (rows h hr).summable (outWork u t T)
  obtain ⟨summ,bound⟩ := workOverlap_abs_bound h hr ht
  have sm : Summable (gain u t T) := by
    refine (summ.of_abs.add overlap.summable).congr fun p => ?_
    exact sub_add_cancel _ _
  rw [show score u t T - workOverlap u r t T = _ from (sm.hasSum.sub overlap).tsum_eq.symm]
  simp_rw [← Real.norm_eq_abs] at summ bound ⊢
  exact (norm_tsum_le_tsum_norm summ).trans bound

end
end APulso.CutFlow
