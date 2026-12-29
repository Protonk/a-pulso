import APulso.QuarterLocal
import APulso.ArcResponse

/-! Local comparison of fourth roots for two attained arcs with
the same force. The force cancels, including at a switch. -/

namespace APulso.QuarterComparison
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set
noncomputable section

variable {u v : ℝ → State} {f : ℝ → Coeffs} {s t η : ℝ}

/-- Use the common-force difference equation with u as reference. -/
private theorem loss (hu : Arc u f 0 t) (hv : Arc v f 0 t) (ht : 0 ≤ t)
    (hη : η ∈ Ioo (0:ℝ) 1)
    (stop : ∀ r ∈ Icc 0 t, minusOne ((v r).val - (u r).val) ≤ η) :
    (arcWeight u 0 t)^((1:ℝ)/4) - (arcWeight v 0 t)^((1:ℝ)/4) ≤
      2 * Real.exp (η/2) / (1-η) * minusOne ((v 0).val - (u 0).val) := by
  let A r := wiener (u r).val
  let B r := wiener (v r).val
  let w r := (v r).val - (u r).val
  have ca : ContinuousOn A (Icc 0 t) :=
    (path_masses hu.regular (fun r _ => (u r).property.1.1) (fun _ _ _ => rfl)).2.1
  have cb : ContinuousOn B (Icc 0 t) :=
    (path_masses hv.regular (fun r _ => (v r).property.1.1) (fun _ _ _ => rfl)).2.1
  have cw := difference_masses hv.regular hu.regular
  exact one_sided ht hη A B (fun r => minusOne (w r)) (fun r => wiener (w r))
    (fun r => plusOne (w r)) ca cb cw.1 cw.2.1 cw.2.2
    (fun _ _ => ⟨tsum_nonneg (fun _ => norm_nonneg _), tsum_nonneg (fun _ => norm_nonneg _),
      minusOne_nonneg _, tsum_nonneg (fun _ => norm_nonneg _),
      tsum_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))⟩)
    (fun r hr => ⟨wiener_interpolation (stateDifference (v r) (u r)),
      wiener_gap (v r) (u r), stop r hr⟩)
    (fun _ _ ha ab hb => (hu.restrict ha hb).difference_integrated (hv.restrict ha hb) ab)

private theorem compare_zero (hu : Arc u f 0 t) (hv : Arc v f 0 t) (ht : 0 ≤ t)
    (hη : η ∈ Ioo (0:ℝ) 1)
    (small : 3 * minusOne ((v 0).val - (u 0).val) < arcWeight u 0 t)
    (cap : minusOne ((v 0).val - (u 0).val) ≤ η * arcWeight u 0 t) :
    |(arcWeight v 0 t)^((1:ℝ)/4) - (arcWeight u 0 t)^((1:ℝ)/4)| ≤
      2 * Real.exp (η/2) / (1-η) * minusOne ((v 0).val - (u 0).val) := by
  have mono := pathWeight_antitone
    (path_masses hu.regular (fun r _ => (u r).property.1.1) (fun _ _ _ => rfl)).2.1
  have stop (r : ℝ) (hr : r ∈ Icc 0 t) : minusOne ((v r).val - (u r).val) ≤ η := by
    have lower : arcWeight u 0 t ≤ arcWeight u 0 r := mono hr (right_mem_Icc.mpr ht) hr.2
    have bound := (hu.restrict le_rfl hr.2).compare (hv.restrict le_rfl hr.2) hr.1
      (small.trans_le lower)
    apply le_of_mul_le_mul_left _ (show 0 < arcWeight u 0 r from Real.exp_pos _)
    linarith only [bound,abs_nonneg (arcWeight v 0 r - arcWeight u 0 r),
      cap.trans (mul_le_mul_of_nonneg_left lower hη.1.le)]
  rw [abs_sub_le_iff]
  refine ⟨?_,loss hu hv ht hη stop⟩
  rw [minusOne_sub_rev]
  exact loss hv hu ht hη fun r hr => (minusOne_sub_rev _ _).trans_le (stop r hr)

/-- Smallness is measured against the discount of u alone. It
keeps the gap below η on all prefixes. The factor tends to two
as η tends to zero. -/
theorem compare (hu : Arc u f s t) (hv : Arc v f s t) (st : s ≤ t)
    (hη : η ∈ Ioo (0:ℝ) 1)
    (small : 3 * minusOne ((v s).val - (u s).val) < arcWeight u s t)
    (cap : minusOne ((v s).val - (u s).val) ≤ η * arcWeight u s t) :
    |(arcWeight v s t)^((1:ℝ)/4) - (arcWeight u s t)^((1:ℝ)/4)| ≤
      2 * Real.exp (η/2) / (1-η) * minusOne ((v s).val - (u s).val) := by
  have bound := compare_zero hu.shift hv.shift (sub_nonneg.mpr st) hη
    (by rw [add_zero, Arc.shift_weight]; exact small)
    (by rw [add_zero, Arc.shift_weight]; exact cap)
  simpa only [Arc.shift_weight, add_zero] using bound

end
end APulso.QuarterComparison
