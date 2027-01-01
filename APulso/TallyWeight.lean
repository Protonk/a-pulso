import APulso.TallyRows
import APulso.TallyStripMeasure
import APulso.TallyMoment

/-! The receiving column can span much more time than the giving
column. One weight controls both the cost of undoing it and the
weighted integral of the squared slope. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {u g : ℝ → State} {s r a t b T σ L C N : ℝ} {F : Finset Lattice}

def receiptWeight (u : ℝ → State) (a t L x : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (t-a) / L * Brocot.slopeSize (u x))

def weightedStrip (u g : ℝ → State) (r a t σ L : ℝ) (p : Lattice) (x : ℝ) : ℝ :=
  lowerStrip u g r t σ p x / receiptWeight u a t L x

theorem receiptWeight_one (u : ℝ → State) (a t x : ℝ) (lp : 0 < L) :
    1 ≤ receiptWeight u a t L x := by
  apply Real.one_le_sqrt.mpr
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

theorem receiptWeight_sq (u : ℝ → State) (a t x : ℝ) (lp : 0 < L) :
    receiptWeight u a t L x ^ 2 = 1 + Real.sqrt (t-a) / L * Brocot.slopeSize (u x) :=
  Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg (by positivity) (sq_nonneg _)))

theorem weight_cont (run : Run u g s T) (sa : s ≤ a) (at' : a ≤ t) (lt : t < T) (L : ℝ) :
    ContinuousOn (receiptWeight u a t L) (uIcc a t) := by
  rw [uIcc_of_le at']
  exact (continuousOn_const.add
    ((run.arc t ⟨sa.trans at',lt⟩).slope_cont.mono (Icc_subset_Icc_left sa)
      |>.const_mul (Real.sqrt (t-a) / L))).sqrt

theorem weight_cost_of_diss (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t ≤ b) (bt : b < T)
    (scale : 1 ≤ L) (diss : (∫ x in a..t, Brocot.slopeSize (u x)) ≤ C*L*Real.sqrt (t-a)) :
    (∫ x in a..t, receiptWeight u a t L x ^ 2) ≤ (1+C)*(t-a) := by
  have lp := zero_lt_one.trans_le scale
  have yc := (run.arc t ⟨hr.1.trans (ra.trans at'.le),tb.trans_lt bt⟩).slope_cont.mono
    (Icc_subset_Icc_left (hr.1.trans ra))
  have yi := (yc.intervalIntegrable_of_Icc (μ := volume) at'.le).const_mul (Real.sqrt (t-a) / L)
  have eq (x) : receiptWeight u a t L x ^ 2 =
      1 + Real.sqrt (t-a) / L * Brocot.slopeSize (u x) := by
    exact receiptWeight_sq u a t x lp
  simp_rw [eq]
  rw [intervalIntegral.integral_add intervalIntegrable_const yi,
    intervalIntegral.integral_const,smul_eq_mul,mul_one,intervalIntegral.integral_const_mul]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left diss
    (by positivity : 0 ≤ Real.sqrt (t-a) / L))) ?_
  have d := Real.sq_sqrt (sub_nonneg.mpr at'.le)
  apply le_of_eq
  field_simp
  linarith only [congrArg (fun v => C*v) d]

theorem weight_cost (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t ≤ b) (bt : b < T)
    (cap : ClockEnergy u r b L C) :
    (∫ x in a..t, receiptWeight u a t L x ^ 2) ≤ (1+C)*(t-a) :=
  weight_cost_of_diss run hr ra at' tb bt cap.scale (cap.diss a t ra at' tb)

theorem on_part {f : ℝ → ℝ} {x y : ℝ} (hf : IntervalIntegrable f volume r T)
    (rx : r ≤ x) (xy : x ≤ y) (yt : y ≤ T) : IntervalIntegrable f volume x y := by
  refine hf.mono_set ?_
  rw [uIcc_of_le xy,uIcc_of_le (rx.trans (xy.trans yt))]
  exact Icc_subset_Icc rx yt

theorem weightedStrip_le (u g : ℝ → State) (r a t σ x : ℝ) (lp : 0 < L) (p : Lattice) :
    0 ≤ weightedStrip u g r a t σ L p x ∧
      weightedStrip u g r a t σ L p x ≤ lowerStrip u g r t σ p x := by
  have large := receiptWeight_one u a t x lp
  exact ⟨div_nonneg (lowerStrip_nn ..) (zero_le_one.trans large),
    div_le_self (lowerStrip_nn ..) large⟩

theorem weightedStrip_sq_integrable (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a ≤ t) (lt : t < T) (σ : ℝ) (lp : 0 < L) (p : Lattice) :
    IntervalIntegrable (fun x => (weightedStrip u g r a t σ L p x)^2) volume a t := by
  have pos (x) (_ : x ∈ uIcc a t) : receiptWeight u a t L x ≠ 0 :=
    (zero_lt_one.trans_le (receiptWeight_one u a t x lp)).ne'
  have c := ((weight_cont run (hr.1.trans ra) at' lt L).inv₀ pos).pow 2
  simpa only [weightedStrip,div_eq_mul_inv,mul_pow,Pi.pow_apply,Pi.inv_apply] using
    (on_part (lowerStrip_sq_integrable run hr t σ p) ra at' lt.le).mul_continuousOn c

private theorem work_bill (v : State) (p : Lattice) {z R : ℝ}
    (nn : 0 ≤ z) (le : z ≤ ‖out v {p}‖) (cap : ‖v.val p‖^2 ≤ R) :
    z^2 ≤ R * (4*‖bilinear v.val v.val p‖^2) := by
  rw [out,Finset.sum_singleton,norm_neg,LineWork.work,norm_mul,Real.norm_of_nonneg zero_le_two]
    at le
  have est := le.trans (mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) zero_le_two)
  exact (pow_le_pow_left₀ nn est 2).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right cap (by positivity)))

theorem upperStrip_work (u g : ℝ → State) (r t σ y : ℝ) (p : Lattice) :
    (upperStrip u g r t σ p y)^2 ≤ ‖(u t).val p‖^2 *
      (4*‖bilinear (u y).val (u y).val p‖^2) := by
  unfold upperStrip
  split
  · rename_i h
    exact work_bill _ _ (matched_nn ..) (matched_le ..) h.2.le
  · rw [zero_pow (by decide : 2 ≠ 0)]; positivity

theorem lowerStrip_work (u g : ℝ → State) (r t x : ℝ) (small : σ ≤ 1/4) (p : Lattice) :
    (lowerStrip u g r t σ p x)^2 ≤ ‖(u t).val p‖^2 *
      (4*‖bilinear (u x).val (u x).val p‖^2) := by
  unfold lowerStrip
  split
  · rename_i h
    have h' : ‖(u x).val p‖^2 ≤ ‖(u t).val p‖^2 := by
      linarith only [h.2,mul_le_mul_of_nonneg_right small (sq_nonneg ‖(u t).val p‖),
        sq_nonneg ‖(u t).val p‖]
    exact work_bill _ _ (receiving_nn ..) (receiving_le ..) h'
  · rw [zero_pow (by decide : 2 ≠ 0)]; positivity

theorem weightedStrip_work (u g : ℝ → State) (r a t x : ℝ)
    (small : σ ≤ 1/4) (p : Lattice) (lp : 0 < L) :
    (weightedStrip u g r a t σ L p x)^2 / ‖(u t).val p‖^2 ≤
      4 * ‖bilinear (u x).val (u x).val p‖^2 / (receiptWeight u a t L x)^2 := by
  have wp := zero_lt_one.trans_le (receiptWeight_one u a t x lp)
  by_cases hp : 0 < ‖(u t).val p‖^2
  · rw [weightedStrip,div_pow,div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_iff₀' hp).mpr (lowerStrip_work _ _ _ _ _ small p))
      (sq_nonneg _)
  rw [le_antisymm (le_of_not_gt hp) (sq_nonneg _),div_zero]
  positivity

theorem weight_slope (u : ℝ → State) (a t x : ℝ) (at' : a < t) (lp : 0 < L) :
    (Brocot.slopeSize (u x))^2 / (receiptWeight u a t L x)^2 ≤
      L / Real.sqrt (t-a) * Brocot.slopeSize (u x) := by
  have dp := Real.sqrt_pos.mpr (sub_pos.mpr at')
  have wp := zero_lt_one.trans_le (receiptWeight_one u a t x lp)
  have yn : 0 ≤ Brocot.slopeSize (u x) := sq_nonneg _
  rw [div_le_iff₀ (sq_pos_of_pos wp),receiptWeight_sq u a t x lp,mul_add,mul_one]
  refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
  field_simp

end
end APulso.CutFlow
