import APulso.CompanyRead
import APulso.PriorCover

/-! Compare a company's earlier signed receipts with the cost of
its later gifts. Each nonempty sublist may use its own earlier dates. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

/-- Growth after charging the absolute work of the force and all omissions. -/
def coverReceipt (u g : ℝ → State) (X : Lattice → ℝ → ℝ) (F : Finset Lattice)
    (q : ℝ) : ℝ :=
  ∑ i ∈ F, (rowRate u g q i - |2 * inner ℝ ((u q).val i) ((g q).val i)| - X i q)

/-- Outward nonlinear work with the cost of omissions added. -/
def coverDemand (u : ℝ → State) (X : Lattice → ℝ → ℝ) (F : Finset Lattice)
    (q : ℝ) : ℝ :=
  ∑ i ∈ F, (-LineWork.work (u q) i + X i q)

theorem coverReceipt_le_neg_demand (u g : ℝ → State) (X : Lattice → ℝ → ℝ)
    (F : Finset Lattice) (q : ℝ) :
    coverReceipt u g X F q ≤ -coverDemand u X F q := by
  rw [coverReceipt,coverDemand,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [rowRate_eq]
  linarith only [mul_nonneg (sq_nonneg (length i)) (sq_nonneg ‖(u q).val i‖),
    le_abs_self (2 * inner ℝ ((u q).val i) ((g q).val i))]

variable {u g : ℝ → State} {s r a t b T x c y l : ℝ}
  {X : Lattice → ℝ → ℝ} {F : Finset Lattice}

private theorem force_charge_cont (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y)
    (yt : y < T) (i : Lattice) :
    ContinuousOn (fun q => |2 * inner ℝ ((u q).val i) ((g q).val i)|) (Icc x y) := by
  have arc := (run.arc y ⟨sx.trans xy,yt⟩).restrict sx le_rfl
  have cg := (OutputMass.row_cont run.force3 i).mono (Icc_subset_Icc sx yt.le)
  exact (((OutputMass.row_cont arc.regular i).inner (𝕜 := ℝ) cg).const_mul 2).abs

theorem coverReceipt_cont (run : Run u g s T) (cost : BandError u s T X)
    (sx : s ≤ x) (xy : x ≤ y) (yt : y < T) (F : Finset Lattice) :
    ContinuousOn (coverReceipt u g X F) (Icc x y) := by
  refine continuousOn_finsetSum F ?_
  intro i _
  exact ((rowRate_cont run sx xy yt i).sub (force_charge_cont run sx xy yt i)).sub
    ((cost.cont y ⟨sx.trans xy,yt⟩ i).mono (Icc_subset_Icc_left sx))

theorem coverDemand_cont (run : Run u g s T) (cost : BandError u s T X)
    (sx : s ≤ x) (xy : x ≤ y) (yt : y < T) (F : Finset Lattice) :
    ContinuousOn (coverDemand u X F) (Icc x y) := by
  have arc := (run.arc y ⟨sx.trans xy,yt⟩).restrict sx le_rfl
  refine continuousOn_finsetSum F ?_
  intro i _
  have work : ContinuousOn (fun q => LineWork.work (u q) i) (Icc x y) :=
    ((OutputMass.row_cont arc.regular i).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont arc i)).const_mul 2
  exact work.neg.add ((cost.cont y ⟨sx.trans xy,yt⟩ i).mono (Icc_subset_Icc_left sx))

theorem export_le_coverDemand (u : ℝ → State) (q : ℝ) (nn : ∀ i ∈ F, 0 ≤ X i q) :
    -(∑ i ∈ F, LineWork.work (u q) i) ≤ coverDemand u X F q := by
  rw [coverDemand,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  exact le_add_of_nonneg_right (Finset.sum_nonneg nn)

theorem coverDemand_pos (cost : BandError u s T X) (lp : 0 < l) (ne : F.Nonempty)
    (guard : ∀ i ∈ F, X i y < l * matched u g r y i) :
    0 < coverDemand u X F y := by
  refine Finset.sum_pos (fun i hi => ?_) ne
  have nn := cost.nn i y
  have pos := pos_of_mul_pos_right (nn.trans_lt (guard i hi)) lp.le
  exact add_pos_of_pos_of_nonneg (neg_pos.mpr ((matched_pos ..).mp pos).2.2.1) nn

/-- The signed receipt on any attained interval is the energy difference
less the two charges, row by row. -/
theorem coverReceipt_integral (run : Run u g s T) (cost : BandError u s T X)
    (sx : s ≤ x) (xy : x ≤ y) (yt : y < T) (F : Finset Lattice) :
    (∫ q in x..y, coverReceipt u g X F q) =
      ∑ i ∈ F, (‖(u y).val i‖^2 - ‖(u x).val i‖^2 - rowError u g x y i -
        ∫ q in x..y, X i q) := by
  have rate (i) := (rowRate_cont run sx xy yt i).intervalIntegrable_of_Icc (μ := volume) xy
  have charge (i) := (force_charge_cont run sx xy yt i).intervalIntegrable_of_Icc (μ := volume) xy
  have row (i) (_ : i ∈ F) := ((rate i).sub (charge i)).sub (cost.integrable sx xy yt i)
  unfold coverReceipt
  rw [intervalIntegral.integral_finsetSum row]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_sub ((rate i).sub (charge i)) (cost.integrable sx xy yt i),
    intervalIntegral.integral_sub (rate i) (charge i),rowRate_integral run sx xy yt,rowError]

/-- The net growth margin is still available after paying the entire
later demand, since the receipt there is at most minus that demand. -/
theorem prior_cover_of_margin (run : Run u g s T) (cost : BandError u s T X)
    (sx : s ≤ x) (xc : x < c) (cy : c < y) (yt : y < T) (lp : 0 < l) (ne : F.Nonempty)
    (guard : ∀ i ∈ F, ∀ q ∈ Icc c y, X i q < l * matched u g r q i)
    (margin : ∀ i ∈ F, 99/200 * ‖(u y).val i‖^2 + rowError u g x y i +
      (∫ q in x..y, X i q) < ‖(u y).val i‖^2 - ‖(u x).val i‖^2) :
    PriorCover (coverReceipt u g X F) (coverDemand u X F) x c y
      (99/200 * ∑ i ∈ F, ‖(u y).val i‖^2) := by
  have sc := sx.trans xc.le
  have xy := xc.trans cy
  have rc := coverReceipt_cont run cost sx xc.le (cy.trans yt) F
  have dc := coverDemand_cont run cost sc cy.le yt F
  refine prior_cover xc cy rc dc
    (fun q hq => coverDemand_pos cost lp ne (fun i hi => guard i hi q hq))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
  have whole : 99/200 * (∑ i ∈ F, ‖(u y).val i‖^2) < ∫ q in x..y, coverReceipt u g X F q := by
    rw [coverReceipt_integral run cost sx xy.le yt F,Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty ne fun i hi => ?_
    linarith only [margin i hi]
  have late := (coverReceipt_cont run cost sc cy.le yt F).intervalIntegrable_of_Icc
    (μ := volume) cy.le
  have pay := intervalIntegral.integral_mono_on cy.le late
    (dc.intervalIntegrable_of_Icc cy.le).neg (fun q _ => coverReceipt_le_neg_demand u g X F q)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at pay
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rc.intervalIntegrable_of_Icc xc.le) late] at whole
  linarith only [whole,pay]

/-- The two open intervals are chosen before the start x, the later
closed interval and the sublist. For each such choice a single map
works for every subdivision of the later interval. A new charge Y
can replace X up to the factor 1/l already paid for in the proof. -/
theorem CompanyReading.prior_cover_with {Y : Lattice → ℝ → ℝ} {L δ M : ℝ} {E : Lattice → ℝ}
    {z : ℝ × ℝ} {S : Finset Lattice}
    (read : CompanyReading u g r a t b L δ M E X l z S)
    (run : Run u g s T) (sa : s ≤ a) (bt : b < T) (cost : BandError u s T X) (lp : 0 < l)
    (newCost : BandError u s T Y) (le : ∀ i t, Y i t ≤ X i t/l) :
    ∃ i j i' j', z.1 ∈ Ioo i j ∧ z.2 ∈ Ioo i' j' ∧
      Ioo i j ⊆ Ioo a t ∧ Ioo i' j' ⊆ Ioo t b ∧
      ∀ x ∈ Ioo i j, ∀ c y, c < y → Icc c y ⊆ Ioo i' j' →
      ∀ F ⊆ S, F.Nonempty →
        (∀ p ∈ F, X p x < l * (1 * LineWork.work (u x) p)) ∧
        (∀ q ∈ Icc c y, ∀ p ∈ F, X p q < l * (-1 * LineWork.work (u q) p)) ∧
        PriorCover (coverReceipt u g Y F) (coverDemand u Y F) x c y
        (99/200 * ∑ p ∈ F, ‖(u y).val p‖^2) := by
  obtain ⟨i,j,i',j',first,last,early,late,good⟩ := read.shared
  refine ⟨i,j,i',j',first,last,early,late,?_⟩
  intro x hx c y cy inside F sub ne
  have hc := inside (left_mem_Icc.mpr cy.le)
  have hy := inside (right_mem_Icc.mpr cy.le)
  have sx := sa.trans (early hx).1.le
  have yt := (late hy).2.trans bt
  have xc := (early hx).2.trans (late hc).1
  have xy := xc.trans cy
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have gate := (good p (sub hp) x hx y hy).1
    have pos := pos_of_mul_pos_right ((cost.nn p x).trans_lt gate) lp.le
    exact gate.trans_le (mul_le_mul_of_nonneg_left (receiving_le_import pos) lp.le)
  · intro q hq p hp
    have gate := (good p (sub hp) x hx q (inside hq)).2.1
    have pos := pos_of_mul_pos_right ((cost.nn p q).trans_lt gate) lp.le
    exact gate.trans_le (mul_le_mul_of_nonneg_left (matched_le_export pos) lp.le)
  refine prior_cover_of_margin (r := r) run newCost sx xc cy yt zero_lt_one ne ?_ ?_
  · intro p hp q hq
    rw [one_mul]
    exact (le p q).trans_lt ((div_lt_iff₀' lp).mpr (good p (sub hp) x hx q (inside hq)).2.1)
  · intro p hp
    have smaller := intervalIntegral.integral_mono_on xy.le (newCost.integrable sx xy.le yt p)
      ((cost.integrable sx xy.le yt p).div_const l) (fun t _ => le p t)
    rw [intervalIntegral.integral_div] at smaller
    exact lt_of_le_of_lt (add_le_add le_rfl smaller) (good p (sub hp) x hx y hy).2.2.2.2.2

/-- In particular the original charge always works for 0 < l ≤ 1. -/
theorem CompanyReading.prior_cover {L δ M : ℝ} {E : Lattice → ℝ}
    {z : ℝ × ℝ} {S : Finset Lattice}
    (read : CompanyReading u g r a t b L δ M E X l z S)
    (run : Run u g s T) (sa : s ≤ a) (bt : b < T) (cost : BandError u s T X) (hl : l ∈ Ioc (0:ℝ) 1) :
    ∃ i j i' j', z.1 ∈ Ioo i j ∧ z.2 ∈ Ioo i' j' ∧
      Ioo i j ⊆ Ioo a t ∧ Ioo i' j' ⊆ Ioo t b ∧
      ∀ x ∈ Ioo i j, ∀ c y, c < y → Icc c y ⊆ Ioo i' j' →
      ∀ F ⊆ S, F.Nonempty →
        (∀ p ∈ F, X p x < l * (1 * LineWork.work (u x) p)) ∧
        (∀ q ∈ Icc c y, ∀ p ∈ F, X p q < l * (-1 * LineWork.work (u q) p)) ∧
        PriorCover (coverReceipt u g X F) (coverDemand u X F) x c y
        (99/200 * ∑ p ∈ F, ‖(u y).val p‖^2) :=
  read.prior_cover_with run sa bt cost hl.1 cost fun i q =>
    (le_div_iff₀ hl.1).mpr (mul_le_of_le_one_right (cost.nn i q) hl.2)

end
end APulso.CutFlow
