import APulso.CutOverlap
import APulso.CutSplit

/-! A row counts only to the extent that it gained and then lost by
nonlinear work, and its squared amplitude at the middle date exceeds
both endpoint values. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set MeasureTheory
noncomputable section

def peakRow (u : ℝ → State) (r t b : ℝ) (p : Lattice) : ℝ :=
  max (min (min (gain u r t p) (loss u t b p))
    (min (‖(u t).val p‖^2 - ‖(u r).val p‖^2) (‖(u t).val p‖^2 - ‖(u b).val p‖^2))) 0

theorem peakRow_nn (u : ℝ → State) (r t b : ℝ) (p : Lattice) :
    0 ≤ peakRow u r t b p := le_max_right _ _

theorem peakRow_le (u : ℝ → State) (r t b : ℝ) (p : Lattice) :
    peakRow u r t b p ≤ loss u t b p :=
  max_le (le_trans (min_le_left _ _) (min_le_right _ _)) (loss_nn ..)

variable {u g : ℝ → State} {s T r t b : ℝ}

/-- The change of the budget includes exactly the force cost on the interval. -/
private theorem budget_diff (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T)
    (p : Lattice) :
    lossBudget u g r T p - lossBudget u g t T p =
      length p ^ 2 * (‖(u r).val p‖^2 - ‖(u t).val p‖^2) +
      (∫ q in r..t, ‖(g q).val p‖^2) := by
  have c : ContinuousOn (fun q => ‖(g q).val p‖^2) (Icc s T) :=
    (OutputMass.row_cont h.force3 p).norm.pow 2
  have a := (c.mono (Icc_subset_Icc hr.1 ht.2.le)).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have b := (c.mono (Icc_subset_Icc_left (hr.1.trans ht.1))).intervalIntegrable_of_Icc
    (μ := volume) ht.2.le
  simp only [lossBudget, profile, pow_one, ← intervalIntegral.integral_add_adjacent_intervals a b]
  ring

/-- A positive signed outflow spends at least that much of the budget
in squared-frequency units. The inequality also holds for negative outflow. -/
private theorem out_budget (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T)
    (p : Lattice) :
    length p ^ 2 * (∫ q in r..t, out (u q) {p}) ≤
      lossBudget u g r T p - lossBudget u g t T p := by
  rcases ht.1.eq_or_lt with eq | lt
  · simp [eq]
  rw [budget_diff h hr ht]
  have past : Run u g s t :=
    ⟨hr.1.trans_lt lt, h.force.mono (Icc_subset_Icc_right ht.2.le),
      fun q hq => h.arc q ⟨hq.1,hq.2.trans ht.2⟩⟩
  have bound := signed_gain_row past ⟨hr.1,lt⟩ p (sq_nonneg _) le_rfl
  rw [past.trace_eq (v := u) (fun _ _ => rfl) (h.arc t ⟨hr.1.trans ht.1,ht.2⟩)] at bound
  have heat := intervalIntegral.integral_nonneg (μ := volume) (f := fun q =>
    length p ^ 2 * profile 1 (u q).val p ^ 2) ht.1
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith only [bound, heat]

/-- Restart at a date whose row budget fits the original one. -/
private theorem restart_loss (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T)
    (hb : b ∈ Ico t T) (p : Lattice) (fits : lossBudget u g t T p ≤ lossBudget u g r T p) :
    loss u t b p ≤ lossSpeed u g s r T p * (b-t) := by
  have st : t ∈ Ico s T := ⟨hr.1.trans ht.1,ht.2⟩
  have inc := loss_increment h st (left_mem_Icc.mpr ht.2.le) (Ico_subset_Icc_self hb) p
  rw [show loss u t t p = 0 by simp [loss], sub_zero, abs_of_nonneg (loss_nn ..),
    abs_of_nonneg (sub_nonneg.mpr hb.1)] at inc
  apply inc.trans
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hb.1)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt fits)
    (mul_nonneg zero_le_two ((energy_nn _).trans (h.energy_le hr)))

private theorem budget_cont (h : Run u g s T) (ht : t ∈ Ico s T) (hb : b ∈ Ico t T)
    (p : Lattice) : ContinuousOn (fun x => lossBudget u g x T p) (Icc t b) := by
  have a := h.arc b ⟨ht.1.trans hb.1,hb.2⟩
  have i := (((OutputMass.row_cont h.force3 p).norm.pow 2).mono
    (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc (μ := volume) ht.2.le
  have c := intervalIntegral.continuousOn_primitive_interval' i right_mem_uIcc
  rw [uIcc_of_le ht.2.le] at c
  refine ContinuousOn.add ((((OutputMass.row_cont a.regular p).norm.const_mul
    (length p ^ 1)).pow 2).mono (Icc_subset_Icc_left ht.1)) ?_
  apply (c.neg.mono (Icc_subset_Icc_right hb.2.le)).congr
  intro x _
  exact intervalIntegral.integral_symm T x

/-- Until the budget returns to its earlier level the excess pays for
the outflow. From a return date onward we can restart the clipped loss. -/
private theorem excess_spent (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T)
    (hb : b ∈ Ico t T) (p : Lattice) (high : lossBudget u g r T p ≤ lossBudget u g t T p) :
    length p ^ 2 * ((∫ q in t..b, out (u q) {p}) - lossSpeed u g s r T p * (b-t)) ≤
      lossBudget u g t T p - lossBudget u g r T p := by
  have st : t ∈ Ico s T := ⟨hr.1.trans ht.1,ht.2⟩
  have nn := lossSpeed_nn h hr p
  by_cases still : lossBudget u g r T p ≤ lossBudget u g b T p
  · exact (mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg nn (sub_nonneg.mpr hb.1))) (sq_nonneg _)).trans
      ((out_budget h st hb p).trans (sub_le_sub_left still _))
  obtain ⟨y,hy,eq⟩ := intermediate_value_Icc' hb.1 (budget_cont h st hb p)
    (show lossBudget u g r T p ∈ Icc _ _ from ⟨le_of_not_ge still,high⟩)
  have yt : y ∈ Ico t T := ⟨hy.1,hy.2.trans_lt hb.2⟩
  have yr : y ∈ Ico r T := ⟨ht.1.trans hy.1,yt.2⟩
  have sy : y ∈ Ico s T := ⟨st.1.trans hy.1,yt.2⟩
  have after := (restart_loss h hr yr ⟨hy.2,hb.2⟩ p eq.le).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hy.1 b) nn)
  have split : (∫ q in t..y, out (u q) {p}) + (∫ q in y..b, out (u q) {p}) =
      ∫ q in t..b, out (u q) {p} := by
    linarith only [work_split h st yt p, work_split h st hb p, work_split h sy ⟨hy.2,hb.2⟩ p]
  rw [← split, ← eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (out_budget h st yt p)
  exact sub_le_iff_le_add.mpr (add_le_add le_rfl ((le_max_left _ _).trans after))

/-- At three attained dates, the loss missed by the four simultaneous
tests costs at most the original loss speed and the short force integral. -/
theorem peakRow_bound (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T)
    (hb : b ∈ Ico t T) (p : Lattice) :
    loss u t b p - peakRow u r t b p ≤
      lossSpeed u g s r T p * (b-t) + (∫ q in t..b, ‖(g q).val p‖^2) := by
  have force : 0 ≤ ∫ q in t..b, ‖(g q).val p‖^2 :=
    intervalIntegral.integral_nonneg hb.1 fun _ _ => sq_nonneg _
  have speed := mul_nonneg (lossSpeed_nn h hr p) (sub_nonneg.mpr hb.1)
  by_cases cheap : loss u t b p ≤ lossSpeed u g s r T p * (b-t)
  · exact (sub_le_self _ (peakRow_nn ..)).trans (cheap.trans (le_add_of_nonneg_right force))
  have pos := speed.trans_lt (lt_of_not_ge cheap)
  have hp : p ≠ 0 := by
    intro eq
    simp [eq,loss,out,LineWork.work,(u _).property.1.1] at pos
  have lp : 1 ≤ length p ^ 2 := one_le_pow₀ (frequency_gap hp)
  have raw : loss u t b p = ∫ q in t..b, out (u q) {p} :=
    max_eq_left ((lt_max_iff.mp pos).resolve_right (lt_irrefl _)).le
  have high : lossBudget u g r T p ≤ lossBudget u g t T p :=
    le_of_not_ge fun fits => cheap (restart_loss h hr ht hb p fits)
  have paid := excess_spent h hr ht hb p high
  rw [← raw] at paid
  have covered := (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (le_add_of_nonneg_right force) _) (sq_nonneg _)).trans paid
  apply sub_le_comm.mpr
  apply le_max_of_le_left
  refine le_min (le_min ?_ (sub_le_self _ (add_nonneg speed force))) (le_min ?_ ?_)
  · apply le_max_of_le_left
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le lp)
    linarith only [covered, out_budget h hr ht p]
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le lp)
    have early : 0 ≤ ∫ q in r..t, ‖(g q).val p‖^2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
    linarith only [covered, budget_diff h hr ht p, early]
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le lp)
    have st : t ∈ Ico s T := ⟨hr.1.trans ht.1,ht.2⟩
    have last := out_budget h st hb p
    rw [← raw,budget_diff h st hb p] at last
    linarith only [last, mul_nonneg (sq_nonneg (length p)) speed,
      mul_le_mul_of_nonneg_right lp force]

end
end APulso.CutFlow
