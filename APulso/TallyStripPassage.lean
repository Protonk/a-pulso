import APulso.TallyStripHit
import APulso.TallyStripHeat
import APulso.TallyStripRate

/-! A row with net loss and small earlier energy and forcing work
must have two separated passages. Both estimates hold on the same row. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r a t b σ : ℝ} {p : Lattice}

/-- The growth on a single ascent pays the width of the open lower strip. -/
theorem strip_receipt (run : Run u g s T) (hr : r ∈ Ico s T) (ra : r ≤ a)
    (at' : a < t) (tt : t < T) (pos : 0 < σ) (small : σ ≤ 1/4)
    (vp : 0 < ‖(u t).val p‖^2)
    (budget : ‖(u r).val p‖^2 + rowError u g r T p ≤ σ*‖(u t).val p‖^2/500)
    (low : ‖(u a).val p‖^2 ≤ σ*‖(u t).val p‖^2/4) :
    σ*‖(u t).val p‖^2/5 ≤ ∫ q in a..t, lowerStrip u g r t σ p q := by
  have sa := hr.1.trans ra
  have width := mul_pos pos vp
  have high : σ*‖(u t).val p‖^2/2 ≤ ‖(u t).val p‖^2 := by
    linarith only [vp,mul_le_mul_of_nonneg_right small vp.le]
  obtain ⟨x,y,ax,xy,yt,lo,hi,inside⟩ := strip_climb at'.le (rowEnergy_cont run sa tt p)
    low (by linarith only [width]) high
  have yT := yt.trans_lt tt
  obtain ⟨int,cap⟩ := strip_integral_part run hr ra ax xy.le yt tt.le
    (lowerStrip_integrable run hr t σ p) (lowerStrip_nn u g r t σ p) p
  have cost := intervalIntegral.integral_mono_on_of_le_Ioo xy.le
    ((rowRate_cont run (sa.trans ax) xy.le yT p).intervalIntegrable_of_Icc xy.le) int
    (fun q hq => strip_growth_le run hr ((ra.trans ax).trans hq.1.le) (hq.2.trans yT)
      budget (inside q hq))
  rw [rowRate_integral run (sa.trans ax) xy.le yT p,lo,hi] at cost
  linarith only [cost.trans cap,budget,width,sq_nonneg ‖(u r).val p‖]

/-- If the row reaches the lower boundary, the heat formula forces
a substantial gift. Otherwise the work up to the last return to the
starting height is bounded by the forcing error. -/
theorem strip_gift (run : Run u g s T) (hr : r ∈ Ico s T) (rt : r ≤ t)
    (tb : t < b) (bt : b < T) (pos : 0 < σ) (small : σ ≤ 1/4)
    (heat : 4*σ ≤ Real.exp (-2 * length p^2 * (b-t))) (lost : 0 < loss u t b p)
    (tiny : ‖(u r).val p‖^2 + rowError u g r T p ≤ σ/1000 * loss u t b p) :
    σ * loss u t b p ≤ ∫ q in t..b, upperStrip u g r t σ p q := by
  have height := strip_loss_le run hr rt tb.le bt small lost tiny
  have budget := strip_budget pos height tiny
  have vp := (half_pos lost).trans_le height
  have err : rowError u g r T p ≤ loss u t b p / 4000 := by
    linarith only [tiny,mul_le_mul_of_nonneg_right small lost.le,sq_nonneg ‖(u r).val p‖]
  have finish : ‖(u b).val p‖^2 < ‖(u t).val p‖^2 := by
    linarith only [strip_loss_end run hr rt tb.le bt lost,lost,err]
  have sep : σ*‖(u t).val p‖^2 < ‖(u t).val p‖^2 := by
    linarith only [mul_le_mul_of_nonneg_right small vp.le,vp]
  obtain ⟨x,y,tx,xy,yb,top,stop,inside⟩ := strip_descent tb.le
    (rowEnergy_cont run (hr.1.trans rt) bt p) sep finish
  have rx := rt.trans tx
  have sx := hr.1.trans rx
  have yT := yb.trans_lt bt
  obtain ⟨int,cap⟩ := strip_integral_part run hr rt tx xy.le yb bt.le
    (upperStrip_integrable run hr t σ p) (upperStrip_nn u g r t σ p) p
  have pay (q) (hq : q ∈ Ioo x y) :=
    strip_out_le run hr (rx.trans hq.1.le) (hq.2.trans yT) budget (inside q hq)
  rcases stop with hit | rfl
  · have charge := strip_heat xy.le (show 0 ≤ 2 * length p^2 by positivity)
      (rowEnergy_cont run sx yT p) (rowRate_cont run sx xy.le yT p)
      (fun _ hq => (rowRate_deriv run ⟨sx.trans hq.1.le,hq.2.trans yT⟩ p).Ioi_of_Ici)
      int (fun _ => add_nonneg (upperStrip_nn ..) (abs_nonneg _))
      (fun q hq => (pay q hq).2)
    rw [top,hit,← neg_mul 2] at charge
    have subheat : 4*σ ≤ Real.exp (-2 * length p^2 * (y-x)) := by
      apply heat.trans
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left (by linarith only [tx,yb])
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    linarith only [charge.trans cap,mul_le_mul_of_nonneg_right subheat vp.le,
      budget,mul_le_mul_of_nonneg_left height pos.le,sq_nonneg ‖(u r).val p‖,
      mul_pos pos vp]
  · have prior := row_out_le run hr rt tx (xy.trans bt) p
    rw [top] at prior
    have work := integrable run hr {p}
    have left : IntervalIntegrable (fun q => out (u q) {p}) volume t x := by
      apply work.mono_set
      rw [uIcc_of_le tx,uIcc_of_le hr.2.le]
      exact Icc_subset_Icc rt (xy.trans bt).le
    have right : IntervalIntegrable (fun q => out (u q) {p}) volume x y := by
      apply work.mono_set
      rw [uIcc_of_le xy.le,uIcc_of_le hr.2.le]
      exact Icc_subset_Icc rx bt.le
    have after := intervalIntegral.integral_mono_on_of_le_Ioo xy.le right int
      (fun q hq => (pay q hq).1)
    have whole : loss u t y p =
        (∫ q in t..x, out (u q) {p}) + (∫ q in x..y, out (u q) {p}) := by
      rw [intervalIntegral.integral_add_adjacent_intervals left right,loss,
        max_eq_left ((lt_max_iff.mp lost).resolve_right (lt_irrefl _)).le]
    linarith only [whole,after.trans cap,prior,err,mul_le_mul_of_nonneg_right small lost.le,lost]

/-- The two passages and their strict net receipt on any pair of
observation dates with positive restricted rates. -/
theorem strip_passages (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t < b) (bt : b < T) (pos : 0 < σ) (small : σ ≤ 1/4)
    (heat : 4*σ ≤ Real.exp (-2 * length p^2 * (b-t))) (lost : 0 < loss u t b p)
    (tiny : ‖(u r).val p‖^2 + rowError u g r T p ≤ σ/1000 * loss u t b p)
    (low : ‖(u a).val p‖^2 ≤ σ*‖(u t).val p‖^2/4) :
    loss u t b p / 2 ≤ ‖(u t).val p‖^2 ∧
    σ*‖(u t).val p‖^2/5 ≤ (∫ q in a..t, lowerStrip u g r t σ p q) ∧
    σ * loss u t b p ≤ (∫ q in t..b, upperStrip u g r t σ p q) ∧
    ∀ x ∈ Icc a t, ∀ y ∈ Icc t b, 0 < lowerStrip u g r t σ p x →
      0 < upperStrip u g r t σ p y →
      0 < gain u x y p ∧ 0 < ‖(u y).val p‖^2 - ‖(u x).val p‖^2 := by
  have rt := ra.trans at'.le
  have height := strip_loss_le run hr rt tb.le bt small lost tiny
  have budget := strip_budget pos height tiny
  exact ⟨height,strip_receipt run hr ra at' (tb.trans bt) pos small
    ((half_pos lost).trans_le height) budget low,
    strip_gift run hr rt tb bt pos small heat lost tiny,
    fun _ hx _ hy => strip_net run hr (ra.trans hx.1) (hx.2.trans hy.1) (hy.2.trans_lt bt) budget⟩

end
end APulso.CutFlow
