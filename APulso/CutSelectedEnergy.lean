import APulso.CutRemainder

/-! Select one attained date per row in the terminal balance.
The heat and force payments bound the errors for all selections.
The selected Fourier coefficients need not form an attained state. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Set
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

/-- The difference in the row balance is summable for any selection,
even when the selected energy itself has no finite sum. -/
theorem selected_error_summable (h : Run u g s T) {y : Lattice → ℝ}
    (hy : ∀ p, y p ∈ Ico s T) :
    Summable (fun p => outWork u (y p) T p - (‖(u (y p)).val p‖^2 - ‖trace u T p‖^2)) := by
  refine Summable.of_norm_bounded (paid h) fun p => ?_
  rw [Real.norm_eq_abs]
  exact balance_error_le h (hy p) p

/-- Signed work and squared velocity are summable for the same selections. -/
theorem selected_summable_iff (h : Run u g s T) {y : Lattice → ℝ}
    (hy : ∀ p, y p ∈ Ico s T) :
    Summable (fun p => outWork u (y p) T p) ↔ Summable (fun p => ‖(u (y p)).val p‖^2) := by
  have err := selected_error_summable h hy
  have tr := (LineDefect.trace_sum h).summable
  constructor
  · intro work
    exact ((work.sub err).add tr).congr fun _ => by rw [sub_sub_cancel, sub_add_cancel]
  · intro squares
    exact (err.add (squares.sub tr)).congr fun _ => sub_add_cancel ..

variable {α : Type*} {l : Filter α} {y : α → Lattice → ℝ}

/-- A single summable list dominates the absolute errors. Rowwise
approach from below suffices, with no common rate of approach. -/
theorem selected_error_limit (h : Run u g s T)
    (hy : ∀ᶠ z in l, ∀ p, y z p ∈ Ico s T)
    (late : ∀ p, Tendsto (fun z => y z p) l (𝓝[<] T)) :
    Tendsto (fun z => ∑' p, |outWork u (y z p) T p -
      (‖(u (y z p)).val p‖^2 - ‖trace u T p‖^2)|) l (𝓝 0) := by
  have row (p : Lattice) : Tendsto (fun z => |outWork u (y z p) T p -
      (‖(u (y z p)).val p‖^2 - ‖trace u T p‖^2)|) l (𝓝 0) := by
    have sq := ((h.tendsto p).norm.pow 2).sub_const (‖trace u T p‖^2)
    simpa only [Function.comp_def, outWork, sub_self, abs_zero] using
      (((row_late h p).sub sq).abs.comp (late p))
  have lim := tendsto_tsum_of_dominated_convergence
    (f := fun z p => |outWork u (y z p) T p - (‖(u (y z p)).val p‖^2 - ‖trace u T p‖^2)|)
    (g := fun _ => 0) (paid h) row (by
      filter_upwards [hy] with z hz p
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact balance_error_le h (hz p) p)
  simpa only [tsum_zero] using lim

/-- The signed total differs from the selected energy minus the
trace mass by a quantity tending to zero. -/
theorem selected_energy_error (h : Run u g s T)
    (hy : ∀ᶠ z in l, ∀ p, y z p ∈ Ico s T)
    (late : ∀ p, Tendsto (fun z => y z p) l (𝓝[<] T))
    (sm : ∀ᶠ z in l, Summable (fun p => outWork u (y z p) T p)) :
    Tendsto (fun z => (∑' p, outWork u (y z p) T p) -
      ((∑' p, ‖(u (y z p)).val p‖^2) - TerminalMass.mass (trace u T))) l (𝓝 0) := by
  apply squeeze_zero_norm' _ (selected_error_limit h hy late)
  filter_upwards [hy, sm] with z hz work
  have squares := (selected_summable_iff h hz).mp work
  have total := work.hasSum.sub (squares.hasSum.sub (LineDefect.trace_sum h))
  rw [← total.tsum_eq]
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm total.summable.norm

/-- The separate dates recover the gap exactly in the limit when
the selected energy tends to the closing energy of the run. -/
theorem selected_energy_limit_iff (h : Run u g s T)
    (hy : ∀ᶠ z in l, ∀ p, y z p ∈ Ico s T)
    (late : ∀ p, Tendsto (fun z => y z p) l (𝓝[<] T))
    (sm : ∀ᶠ z in l, Summable (fun p => outWork u (y z p) T p)) :
    Tendsto (fun z => ∑' p, outWork u (y z p) T p) l (𝓝 (TerminalMass.gap u g s T)) ↔
      Tendsto (fun z => ∑' p, ‖(u (y z p)).val p‖^2) l (𝓝 (TerminalMass.closing u g s T)) := by
  have err := selected_energy_error h hy late sm
  constructor
  · intro work
    simpa only [TerminalMass.gap, sub_zero, sub_sub_cancel, sub_add_cancel] using
      (work.sub err).add_const (TerminalMass.mass (trace u T))
  · intro squares
    simpa only [TerminalMass.gap, zero_add, sub_add_cancel] using
      err.add (squares.sub_const (TerminalMass.mass (trace u T)))

/-- Dates chosen in [t,T) eventually lie past any fixed r < T.
Each row then tends to T from below. -/
theorem selected_dates (hr : r < T) {y : ℝ → Lattice → ℝ}
    (dates : ∀ᶠ t in 𝓝[<] T, ∀ p, y t p ∈ Ico t T) :
    (∀ᶠ t in 𝓝[<] T, ∀ p, y t p ∈ Ico r T) ∧
      ∀ p, Tendsto (fun t => y t p) (𝓝[<] T) (𝓝[<] T) := by
  constructor
  · filter_upwards [Ico_mem_nhdsLT hr, dates] with t ht ht' p
    exact ⟨ht.1.trans (ht' p).1, (ht' p).2⟩
  intro p
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩,
    dates.mono fun _ ht => (ht p).2⟩
  · intro b hb
    filter_upwards [Ioo_mem_nhdsLT hb, dates] with t ht ht'
    exact ht.1.trans_le (ht' p).1
  · intro b hb
    exact dates.mono fun _ ht => (ht p).2.trans hb

end
end APulso.CutFlow
