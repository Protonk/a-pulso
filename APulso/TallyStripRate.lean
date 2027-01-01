import APulso.TallyStripBalance
import APulso.TallyStripMeasure

/-! Inside an open strip the earlier tests pass. The absolute
forcing work covers the difference between the two rates, after
retaining the useful sign of heat. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows Set Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r a x y q t b σ : ℝ} {p : Lattice}

theorem strip_budget (pos : 0 < σ) (height : loss u t b p / 2 ≤ ‖(u t).val p‖^2)
    (tiny : ‖(u r).val p‖^2 + rowError u g r T p ≤ σ/1000 * loss u t b p) :
    ‖(u r).val p‖^2 + rowError u g r T p ≤ σ*‖(u t).val p‖^2/500 := by
  linarith only [tiny,mul_le_mul_of_nonneg_left height pos.le]

theorem strip_net (run : Run u g s T) (hr : r ∈ Ico s T) (rx : r ≤ x)
    (xy : x ≤ y) (yt : y < T)
    (budget : ‖(u r).val p‖^2 + rowError u g r T p ≤ σ*‖(u t).val p‖^2/500)
    (earlier : 0 < lowerStrip u g r t σ p x) (later : 0 < upperStrip u g r t σ p y) :
    0 < gain u x y p ∧ 0 < ‖(u y).val p‖^2 - ‖(u x).val p‖^2 := by
  unfold lowerStrip at earlier
  unfold upperStrip at later
  split at earlier <;> [rename_i low; exact (lt_irrefl _ earlier).elim]
  split at later <;> [rename_i high; exact (lt_irrefl _ later).elim]
  apply row_gain_of_error run hr rx xy yt
  linarith only [low.2,high.1,budget,sq_nonneg ‖(u r).val p‖,sq_nonneg ‖(u x).val p‖]

theorem strip_growth_le (run : Run u g s T) (hr : r ∈ Ico s T)
    (rq : r ≤ q) (qt : q < T)
    (budget : ‖(u r).val p‖^2 + rowError u g r T p ≤ σ*‖(u t).val p‖^2/500)
    (inside : σ*‖(u t).val p‖^2/4 < ‖(u q).val p‖^2 ∧ ‖(u q).val p‖^2 < σ*‖(u t).val p‖^2/2) :
    rowRate u g q p ≤ lowerStrip u g r t σ p q + |2 * inner ℝ ((u q).val p) ((g q).val p)| := by
  have tests := row_gain_of_error run hr (p := p) le_rfl rq qt (by
    linarith only [budget,inside.1,inside.2])
  rw [lowerStrip,if_pos inside,receiving,if_pos tests,← sub_le_iff_le_add]
  refine le_max_of_le_left (le_min ?_ (sub_le_self _ (abs_nonneg _)))
  rw [rowRate_eq]
  linarith only [le_abs_self (2 * inner ℝ ((u q).val p) ((g q).val p)),
    mul_nonneg (sq_nonneg (length p)) (sq_nonneg ‖(u q).val p‖)]

/-- The same charge bounds signed outward work and the
decrease remaining after heat is accounted for. -/
theorem strip_out_le (run : Run u g s T) (hr : r ∈ Ico s T)
    (rq : r ≤ q) (qt : q < T)
    (budget : ‖(u r).val p‖^2 + rowError u g r T p ≤ σ*‖(u t).val p‖^2/500)
    (inside : σ*‖(u t).val p‖^2 < ‖(u q).val p‖^2 ∧ ‖(u q).val p‖^2 < ‖(u t).val p‖^2) :
    out (u q) {p} ≤ upperStrip u g r t σ p q + |2 * inner ℝ ((u q).val p) ((g q).val p)| ∧
    -(rowRate u g q p + 2 * length p^2 * ‖(u q).val p‖^2) ≤
      upperStrip u g r t σ p q + |2 * inner ℝ ((u q).val p) ((g q).val p)| := by
  have tests := row_gain_of_error run hr (p := p) le_rfl rq qt (by
    linarith only [budget,inside.1,sq_nonneg ‖(u q).val p‖])
  rw [upperStrip,if_pos inside,matched,if_pos tests,out,Finset.sum_singleton,rowRate_eq]
  have heat := mul_nonneg (sq_nonneg (length p)) (sq_nonneg ‖(u q).val p‖)
  have abs₁ := le_abs_self (2 * inner ℝ ((u q).val p) ((g q).val p))
  have abs₂ := neg_le_abs (2 * inner ℝ ((u q).val p) ((g q).val p))
  constructor <;> rw [← sub_le_iff_le_add] <;> refine le_max_of_le_left (le_min ?_ ?_) <;>
    linarith only [heat,abs₁,abs₂]

theorem strip_integral_part (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) (bt : b ≤ T)
    {G : ℝ → ℝ} (ig : IntervalIntegrable G volume r T) (nn : ∀ q, 0 ≤ G q) (p : Lattice) :
    IntervalIntegrable (fun q => G q + |2 * inner ℝ ((u q).val p) ((g q).val p)|) volume x y ∧
    (∫ q in x..y, G q + |2 * inner ℝ ((u q).val p) ((g q).val p)|) ≤
      (∫ q in a..b, G q) + rowError u g r T p := by
  have sub : uIcc x y ⊆ uIcc r T := by
    rw [uIcc_of_le xy,uIcc_of_le hr.2.le]
    exact Icc_subset_Icc (ra.trans ax) (yb.trans bt)
  have g' := ig.mono_set sub
  have f' := (rowError_integrable run hr p).mono_set sub
  refine ⟨g'.add f',?_⟩
  rw [intervalIntegral.integral_add g' f']
  refine add_le_add ?_ (rowError_part run hr (ra.trans ax) xy (yb.trans bt) p)
  apply intervalIntegral.integral_mono_interval ax xy yb (Eventually.of_forall nn)
  apply ig.mono_set
  rw [uIcc_of_le (ax.trans (xy.trans yb)),uIcc_of_le hr.2.le]
  exact Icc_subset_Icc ra bt

end
end APulso.CutFlow
