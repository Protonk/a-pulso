import APulso.CutRemainder
import APulso.RowSupremum

/-! Select a different middle date for each row in (147). The errors
between row excesses and late signed works are summable even when
the two lists themselves are not. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s r T : ℝ} {date : Lattice → ℝ}
variable {α : Type*} {l : Filter α} {y : α → Lattice → ℝ}

/-- The extra score in one row, with its own middle date. -/
def selectedExtra (u : ℝ → State) (r T : ℝ) (date : Lattice → ℝ) (p : Lattice) : ℝ :=
  gain u r (date p) p + gain u (date p) T p - gain u r T p

theorem selectedExtra_nonneg (h : Run u g s T) (hr : r ∈ Ico s T)
    (hy : ∀ p, date p ∈ Ico r T) (p : Lattice) :
    0 ≤ selectedExtra u r T date p := by
  rw [selectedExtra, split_row h hr (hy p)]
  exact add_nonneg (le_min (gain_nn ..) (loss_nn ..)) (le_min (loss_nn ..) (gain_nn ..))

/-- The common-date score of (147) is the sum for a constant selection. -/
theorem selectedExtra_common (h : Run u g s T) (hr : r ∈ Ico s T)
    {t : ℝ} (ht : t ∈ Ico r T) :
    HasSum (selectedExtra u r T (fun _ => t)) (extra u r t T) := by
  rw [extra_eq h hr ht]
  exact ((received_sum h hr ht).add (reverse_summable h hr ht).hasSum).congr_fun
    (split_row h hr ht)

/-- A single summable list controls the late gains at all attained dates. -/
theorem selected_gain_uniform (h : Run u g s T) :
    RowSupremum.Bounds (fun x : Ico s T => gain u x.val T)
      (∑' p, (‖trace u T p‖ ^ 2 + ∫ q in s..T, payment (u q) (g q) p)) := by
  have : Nonempty (Ico s T) := ⟨⟨s,le_rfl,h.lt⟩⟩
  exact RowSupremum.bound ((LineDefect.trace_sum h).summable.add (paid h))
    (fun _ _ => gain_nn ..) (fun x => gain_le h x.property)

theorem selected_gain_summable (h : Run u g s T) (hy : ∀ p, date p ∈ Ico s T) :
    Summable (fun p => gain u (date p) T p) :=
  ((selected_gain_uniform h).select (fun p => ⟨date p,hy p⟩)).1

theorem selected_gain_limit (h : Run u g s T)
    (hy : ∀ᶠ z in l, ∀ p, y z p ∈ Ico s T)
    (late : ∀ p, Tendsto (fun z => y z p) l (𝓝[<] T)) :
    Tendsto (fun z => ∑' p, gain u (y z p) T p) l (𝓝 0) := by
  have lim := tendsto_tsum_of_dominated_convergence
    (f := fun z p => gain u (y z p) T p) (g := fun _ => 0)
    ((LineDefect.trace_sum h).summable.add (paid h)) (fun p => (gain_late h p).comp (late p)) (by
      filter_upwards [hy] with z hz p
      rw [Real.norm_of_nonneg (gain_nn ..)]
      exact gain_le h (hz p) p)
  simpa only [tsum_zero] using lim

/-- Subtract before summing. Each error equals twice the late gain
minus the overlap with the fixed list. -/
theorem selectedExtra_error_sum (h : Run u g s T) (hr : r ∈ Ico s T)
    (hy : ∀ p, date p ∈ Ico r T) :
    HasSum (fun p => selectedExtra u r T date p - outWork u (date p) T p)
      (2 * (∑' p, gain u (date p) T p) -
        SignedOverlap.overlap (outWork u r T) (fun p => outWork u (date p) T p)) := by
  have sm := selected_gain_summable h (date := date)
    (fun p => ⟨hr.1.trans (hy p).1,(hy p).2⟩)
  have ol := SignedOverlap.hasSum_overlap (rows h hr).summable (fun p => outWork u (date p) T p)
  refine ((sm.hasSum.mul_left 2).sub ol).congr_fun fun p => ?_
  have split : outWork u r (date p) p = outWork u r T p - outWork u (date p) T p :=
    eq_sub_iff_add_eq.mpr (work_split h hr (hy p) p)
  let a := outWork u r T p
  let b := outWork u (date p) T p
  change max (-outWork u r (date p) p) 0 + max (-b) 0 - max (-a) 0 - b =
    2 * max (-b) 0 - SignedOverlap.term a b
  rw [split, neg_sub, SignedOverlap.gain_eq]
  have parts : max b 0 + max (-b) 0 = |b| := posPart_add_negPart b
  have diff : max b 0 - max (-b) 0 = b := posPart_sub_negPart b
  linarith only [parts, diff]

theorem selectedExtra_summable_iff (h : Run u g s T) (hr : r ∈ Ico s T)
    (hy : ∀ p, date p ∈ Ico r T) :
    Summable (selectedExtra u r T date) ↔ Summable (fun p => outWork u (date p) T p) := by
  have err := (selectedExtra_error_sum h hr hy).summable
  exact ⟨fun sm => (sm.sub err).congr fun _ => sub_sub_cancel ..,
    fun sm => (err.add sm).congr fun _ => sub_add_cancel ..⟩

/-- The sum of row errors tends to zero under pointwise approach of
the middle dates. This statement requires neither total to be finite. -/
theorem selectedExtra_error_limit (h : Run u g s T) (hr : r ∈ Ico s T)
    (hy : ∀ᶠ z in l, ∀ p, y z p ∈ Ico r T)
    (late : ∀ p, Tendsto (fun z => y z p) l (𝓝[<] T)) :
    Tendsto (fun z => ∑' p, (selectedExtra u r T (y z) p - outWork u (y z p) T p))
      l (𝓝 0) := by
  have gains := selected_gain_limit h
    (hy.mono fun _ hz p => ⟨hr.1.trans (hz p).1,(hz p).2⟩) late
  have ol := SignedOverlap.tendsto_overlap_zero (b := fun z p => outWork u (y z p) T p)
    (rows h hr).summable (fun p => (row_late h p).comp (late p))
  have lim := (gains.const_mul 2).sub ol
  rw [mul_zero, sub_zero] at lim
  exact lim.congr' (hy.mono fun _ hz => (selectedExtra_error_sum h hr hz).tsum_eq.symm)

/-- When the selected signed work is summable, subtract the two totals. -/
theorem selectedExtra_sub_work_limit (h : Run u g s T) (hr : r ∈ Ico s T)
    (hy : ∀ᶠ z in l, ∀ p, y z p ∈ Ico r T)
    (late : ∀ p, Tendsto (fun z => y z p) l (𝓝[<] T))
    (sm : ∀ᶠ z in l, Summable (fun p => outWork u (y z p) T p)) :
    Tendsto (fun z => (∑' p, selectedExtra u r T (y z) p) - (∑' p, outWork u (y z p) T p))
      l (𝓝 0) := by
  refine (selectedExtra_error_limit h hr hy late).congr' ?_
  filter_upwards [hy, sm] with z hz work
  exact ((selectedExtra_summable_iff h hr hz).mpr work).tsum_sub work

/-- In particular the extra score tends to the gap exactly when the
selected signed work does. -/
theorem selectedExtra_limit_iff (h : Run u g s T) (hr : r ∈ Ico s T)
    (hy : ∀ᶠ z in l, ∀ p, y z p ∈ Ico r T)
    (late : ∀ p, Tendsto (fun z => y z p) l (𝓝[<] T))
    (sm : ∀ᶠ z in l, Summable (fun p => outWork u (y z p) T p)) {d : ℝ} :
    Tendsto (fun z => ∑' p, selectedExtra u r T (y z) p) l (𝓝 d) ↔
      Tendsto (fun z => ∑' p, outWork u (y z p) T p) l (𝓝 d) := by
  have diff := selectedExtra_sub_work_limit h hr hy late sm
  constructor
  · intro lim
    simpa only [sub_zero, sub_sub_cancel] using lim.sub diff
  · intro lim
    simpa only [zero_add, sub_add_cancel] using diff.add lim

end
end APulso.CutFlow
