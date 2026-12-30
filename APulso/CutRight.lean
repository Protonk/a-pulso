import APulso.CutPeak
import APulso.CutWeightRow

/-! Let the last of the three dates approach the middle date from
the right. The early tests stay fixed, and only the two final changes
contribute to the rate. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

def rowRate (u g : ℝ → State) (t : ℝ) (p : Lattice) : ℝ :=
  2 * inner ℝ ((u t).val p) (vectorField 1 (u t).val p + (g t).val p)

/-- The common rate of outward nonlinear work and decrease of squared
length, on rows that passed both earlier tests strictly. -/
def matched (u g : ℝ → State) (r t : ℝ) (p : Lattice) : ℝ :=
  if 0 < gain u r t p ∧ 0 < ‖(u t).val p‖^2 - ‖(u r).val p‖^2 then
    max (min (-LineWork.work (u t) p) (-rowRate u g t p)) 0
  else 0

theorem matched_nn (u g : ℝ → State) (r t : ℝ) (p : Lattice) :
    0 ≤ matched u g r t p := by
  unfold matched
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem matched_le (u g : ℝ → State) (r t : ℝ) (p : Lattice) :
    matched u g r t p ≤ ‖out (u t) {p}‖ := by
  unfold matched
  split
  · rw [out, Finset.sum_singleton, Real.norm_eq_abs]
    exact max_le ((min_le_left ..).trans (le_abs_self _)) (abs_nonneg _)
  · exact norm_nonneg _

theorem matched_pos (u g : ℝ → State) (r t : ℝ) (p : Lattice) :
    0 < matched u g r t p ↔ 0 < gain u r t p ∧ ‖(u r).val p‖^2 < ‖(u t).val p‖^2 ∧
      LineWork.work (u t) p < 0 ∧ rowRate u g t p < 0 := by
  unfold matched
  split
  · rename_i ok
    simp [ok.1, sub_pos.mp ok.2]
  · rename_i miss
    rw [← and_assoc]
    exact iff_of_false (lt_irrefl _) (fun a => miss ⟨a.1.1, sub_pos.mpr a.1.2⟩)

variable {u g : ℝ → State} {s T r t ε : ℝ}

theorem rowRate_deriv (h : Run u g s T) (ht : t ∈ Ico s T) (p : Lattice) :
    HasDerivWithinAt (fun b => ‖(u b).val p‖^2) (rowRate u g t p) (Ici t) t := by
  obtain ⟨b,tb,bT⟩ := exists_between ht.2
  exact ((h.arc b ⟨ht.1.trans tb.le,bT⟩).equation t ⟨ht.1,tb⟩ p).norm_sq

private theorem out_right (h : Run u g s T) (ht : t ∈ Ico s T) (p : Lattice) :
    HasDerivWithinAt (fun b => ∫ q in t..b, out (u q) {p}) (out (u t) {p}) (Ici t) t := by
  have d := (terminal_out_rate h ht p).const_sub (∫ q in t..T, out (u q) {p})
  rw [neg_neg] at d
  refine d.congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [Ico_mem_nhdsGE ht.2] with b hb
  exact eq_sub_of_add_eq (work_split h ht hb p)

/-- Only for positive time steps does division preserve the minimum
and maximum. Either failed early test makes the entire row zero. -/
private theorem clip_right {f g : ℝ → ℝ} {x y : ℝ}
    (A B : ℝ) (df : HasDerivWithinAt f x (Ici t) t)
    (dg : HasDerivWithinAt g y (Ici t) t) (ft : f t = 0) (gt : g t = 0) :
    Tendsto (fun b => max (min (min A (max (f b) 0)) (min B (g b))) 0 / (b-t))
      (𝓝[>] t) (𝓝 (if 0 < A ∧ 0 < B then max (min x y) 0 else 0)) := by
  by_cases ok : 0 < A ∧ 0 < B
  · rw [if_pos ok]
    have a := df.Ioi_of_Ici.continuousWithinAt.tendsto.max (tendsto_const_nhds (x := (0:ℝ)))
    have c := dg.Ioi_of_Ici.continuousWithinAt.tendsto
    rw [ft, max_self] at a
    rw [gt] at c
    have sx := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).mp df.Ioi_of_Ici
    have sy := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).mp dg.Ioi_of_Ici
    refine ((sx.min sy).max (tendsto_const_nhds (x := (0:ℝ)))).congr' ?_
    filter_upwards [a.eventually (gt_mem_nhds ok.1), c.eventually (gt_mem_nhds ok.2),
      self_mem_nhdsWithin] with b hb hc bt
    have nn := sub_nonneg.mpr (le_of_lt (show t < b from bt))
    simp only [slope_def_field, ft, gt, sub_zero]
    have div (z : ℝ) : max (z / (b-t)) 0 = max z 0 / (b-t) := by
      simpa only [zero_div] using max_div_div_right nn z 0
    rw [min_eq_right hb.le, min_eq_right hc.le, min_div_div_right nn, div]
    simp [max_min_distrib_right]
  rw [if_neg ok]
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun b => ?_)
  have z : min (min A (max (f b) 0)) (min B (g b)) ≤ 0 := by
    exact le_of_not_gt fun pos => ok ⟨(lt_min_iff.mp (lt_min_iff.mp pos).1).1,
      (lt_min_iff.mp (lt_min_iff.mp pos).2).1⟩
  dsimp only
  rw [max_eq_right z, zero_div]

/-- The exact right slope at the common middle date. -/
theorem peakRow_right (h : Run u g s T) (ht : t ∈ Ico s T) (r : ℝ) (p : Lattice) :
    Tendsto (fun b => peakRow u r t b p / (b-t)) (𝓝[>] t) (𝓝 (matched u g r t p)) := by
  have de := (rowRate_deriv h ht p).const_sub (‖(u t).val p‖^2)
  simpa only [peakRow, loss, matched, out, Finset.sum_singleton] using
    clip_right (gain u r t p) (‖(u t).val p‖^2 - ‖(u r).val p‖^2)
      (out_right h ht p) de (intervalIntegral.integral_same ..) (sub_self _)

theorem peakRow_right_deriv (h : Run u g s T) (ht : t ∈ Ico s T) (r : ℝ) (p : Lattice) :
    HasDerivWithinAt (fun b => peakRow u r t b p) (matched u g r t p) (Ici t) t := by
  have z : peakRow u r t t p = 0 :=
    le_antisymm ((peakRow_le ..).trans (by simp [loss])) (peakRow_nn ..)
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).mpr
  refine (peakRow_right h ht r p).congr' (Eventually.of_forall fun b => ?_)
  simp only [slope_def_field,z,sub_zero]

/-- Keep the finite list fixed while the closing date tends down to t.
Strict inequalities at later dates need only give a weak one in the limit. -/
theorem matched_sum_lower (h : Run u g s T) (ht : t ∈ Ico s T) (F : Finset Lattice)
    (large : ∀ b, t < b → b < T →
      ε * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F, peakRow u r t b p) :
    ε / (2 * Real.sqrt (T-t)) ≤ ∑ p ∈ F, matched u g r t p := by
  have root := ((hasDerivAt_id' t).const_sub T).sqrt (sub_pos.mpr ht.2).ne'
  have lower : HasDerivWithinAt (fun b => ε * (Real.sqrt (T-t) - Real.sqrt (T-b)))
      (ε / (2 * Real.sqrt (T-t))) (Ioi t) t := by
    apply ((root.const_sub (Real.sqrt (T-t))).const_mul ε).hasDerivWithinAt.congr_deriv
    ring
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).mp lower
  refine le_of_tendsto_of_tendsto lim (tendsto_finsetSum F fun p _ => peakRow_right h ht r p) ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with b hb
  rw [slope_def_field, sub_self, mul_zero, sub_zero, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (large b hb.1 hb.2).le (sub_nonneg.mpr hb.1.le)

end
end APulso.CutFlow
