import APulso.CompanyBlock
import APulso.HistoryTogether

/-! The same company receives and grows on an open interval and gives
and shrinks on another. Its own two readings are large at the two
selected dates. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

/-- Unweighted readings on the members common to two dates. -/
structure CompanyReading (u g : ℝ → State) (r a t b L δ M : ℝ)
    (E : Lattice → ℝ) (R : Lattice → ℝ → ℝ) (l : ℝ) (z : ℝ × ℝ) (S : Finset Lattice) : Prop where
  early : z.1 ∈ Ioo a t
  late : z.2 ∈ Ioo t b
  shared : ProtectedTogether u g r a t b z.1 z.2 E R l S
  scaled : ScaledReadings δ L (√(t-a)*∑ i ∈ S, receiving u g r z.1 i)
      (√(b-t)*∑ i ∈ S, matched u g r z.2 i)
  receipt : M < ∑ i ∈ S, receiving u g r z.1 i
  giving : M < ∑ i ∈ S, matched u g r z.2 i

variable {u g : ℝ → State} {s r a t b T σ L C K α N Z D l : ℝ}
  {R : Lattice → ℝ → ℝ} {F : Finset Lattice} {U : Lattice → ℝ}

variable {δ M κ : ℝ} {Ω : Set (ℝ × ℝ)} {z : ℝ × ℝ}

/-- On an active row, compare each matched rate with signed work
in the direction of the reading. -/
theorem receiving_le_import {x : ℝ} {i : Lattice} (pos : 0 < receiving u g r x i) :
    receiving u g r x i ≤ 1 * LineWork.work (u x) i := by
  have nn := ((receiving_pos ..).mp pos).2.2.1.le
  rw [one_mul,receiving]
  split
  · exact max_le (min_le_left ..) nn
  · exact nn

theorem matched_le_export {y : ℝ} {i : Lattice} (pos : 0 < matched u g r y i) :
    matched u g r y i ≤ -1 * LineWork.work (u y) i := by
  have nn := neg_nonneg.mpr ((matched_pos ..).mp pos).2.2.1.le
  rw [neg_one_mul,matched]
  split
  · exact max_le (min_le_left ..) nn
  · exact nn

/-- All of these pairs of dates meet the scaled tests. Among them
we will count only dates that also pass both whole-list thresholds
and the headcount. -/
def CompanyRegion (u g : ℝ → State) (r a t b σ L δ : ℝ) (R : Lattice → ℝ → ℝ)
    (l : ℝ) (F : Finset Lattice) (Ω : Set (ℝ × ℝ)) : Prop :=
  let A := protectedEarly u g r a t σ L R l
  let G := protectedRate R l (upperStrip u g r t σ)
  ∀ z ∈ Ω, ScaledReadings δ L (√(t-a)*companyReceipt F A G (receiptWeight u a t L) z)
    (√(b-t)*companyGiving F A G z)

theorem company_deadline (run : Run u g s T) (dp : 0 < δ) (kp : 0 < κ)
    (M : ℝ) :
    ∃ w < T, ∀ a t b L : ℝ, w < a → s ≤ a → a < t → t < b → b < T → 1 ≤ L →
      κ*(L*√(b-t)) ≤ score u t b → √(t-a)*M ≤ δ ∧ √L*(√(b-t)*M) ≤ δ := by
  obtain ⟨B,bp,cap⟩ := attained_score_bound run
  let f (d : ℝ) := √d*|M|
  let g' (d : ℝ) := √(B/κ*√d)*|M|
  have fc : Continuous f := by unfold f; fun_prop
  have gc : Continuous g' := by unfold g'; fun_prop
  have small := (fc.continuousAt (x := 0)).eventually (gt_mem_nhds (show f 0 < δ by simpa [f] using dp))
  have small' := (gc.continuousAt (x := 0)).eventually (gt_mem_nhds (show g' 0 < δ by simpa [g'] using dp))
  obtain ⟨d,hd,fd,gd⟩ := (eventually_mem_nhdsWithin.and
    ((small.and small').filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  change 0 < d at hd
  change f d < δ at fd
  change g' d < δ at gd
  refine ⟨T-d,by linarith,?_⟩
  intro a t b L wa sa at' tb bt lo large
  have lp := zero_lt_one.trans_le lo
  have q : L*√(b-t) ≤ B/κ :=
    (le_div_iff₀' kp).mpr (large.trans (cap t b (sa.trans at'.le) tb bt))
  constructor
  · exact (mul_le_mul_of_nonneg_left (le_abs_self M) (sqrt_nonneg (t-a))).trans
      ((mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by linarith : t-a ≤ d)) (abs_nonneg M)).trans fd.le)
  rw [← mul_assoc]
  have sq : (√L*√(b-t))^2 ≤ B/κ*√d := by
    rw [mul_pow,sq_sqrt lp.le,sq_sqrt (sub_nonneg.mpr tb.le)]
    exact le_trans (le_of_eq (by rw [mul_assoc,← sq,sq_sqrt (sub_nonneg.mpr tb.le)]))
      (mul_le_mul q (sqrt_le_sqrt (by linarith : b-t ≤ d)) (sqrt_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left (le_abs_self M) (by positivity : 0 ≤ √L*√(b-t))).trans
    ((mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le sq) (abs_nonneg M)).trans gd.le)

theorem CompanyRegion.read {E : Lattice → ℝ} (region : CompanyRegion u g r a t b σ L δ R l F Ω)
    (run : Run u g s T) (hr : r ∈ Ico s T) (cost : BandError u s T R)
    (lp : 0 < l) (hl : l < 1) (dp : 0 < δ)
    (h : GuardedBand u g r a t b T σ L C K α N Z D R l F) (safe : ProtectedPassages u g r a t b σ L F U R l)
    (reserve : ∀ i ∈ F, E i ≤ σ*‖(u t).val i‖^2/4)
    (tiny : √(t-a)*M ≤ δ ∧ √L*(√(b-t)*M) ≤ δ)
    (hz : z ∈ Ω) (hx : z.1 ∈ Ioo a t) (hy : z.2 ∈ Ioo t b) :
    CompanyReading u g r a t b L δ M E R l z (company F (protectedEarly u g r a t σ L R l)
      (protectedRate R l (upperStrip u g r t σ)) z) := by
  let S := company F (protectedEarly u g r a t σ L R l)
    (protectedRate R l (upperStrip u g r t σ)) z
  have sub : S ⊆ F := Finset.filter_subset ..
  have shared := protected_together run hr h cost lp hl hx hy sub reserve
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  have scaled : ScaledReadings δ L (√(t-a)*∑ i ∈ S, receiving u g r z.1 i)
      (√(b-t)*∑ i ∈ S, matched u g r z.2 i) := by
    refine (region z hz).mono dp (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
    · refine Finset.sum_le_sum fun i hi => ?_
      rw [safe.factor i (sub hi) z.1 (Ioo_subset_Icc_self hx)]
      exact (protectedRate_le cost lp (lowerStrip_nn ..)).trans (lowerStrip_le ..)
    · exact Finset.sum_le_sum fun i _ => (safe.late_le i z.2).trans (upperStrip_le ..)
  refine ⟨hx,hy,shared,scaled,lt_of_mul_lt_mul_left (tiny.1.trans_lt scaled.1) (sqrt_nonneg _),?_⟩
  exact lt_of_mul_lt_mul_left
    (lt_of_mul_lt_mul_left (tiny.2.trans_lt scaled.2.1) (sqrt_nonneg _)) (sqrt_nonneg _)

end
end APulso.CutFlow
