import APulso.CutLate

/-! Split each row's signed work at the same date. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r t b : ℝ}

/-- Total net gains, taking the positive part after integration. -/
def score (u : ℝ → State) (r b : ℝ) := ∑' p, gain u r b p

def extra (u : ℝ → State) (r t b : ℝ) := score u r t + score u t b - score u r b

def receivedThenSent (u : ℝ → State) (r t b : ℝ) (p : Lattice) :=
  min (gain u r t p) (loss u t b p)

def sentThenReceived (u : ℝ → State) (r t b : ℝ) (p : Lattice) :=
  min (loss u r t p) (gain u t b p)

/-- On the final interval the sum of the net losses includes the gap. -/
theorem total_loss (h : Run u g s T) (hr : r ∈ Ico s T) :
    (∑' p, loss u r T p) = TerminalMass.gap u g s T + score u r T := by
  refine HasSum.tsum_eq (((rows h hr).add (gains h hr).hasSum).congr_fun ?_)
  intro p
  unfold loss gain
  cases le_total (∫ q in r..T, out (u q) {p}) 0 with
  | inl e => rw [max_eq_left (neg_nonneg.mpr e), max_eq_right e, add_neg_cancel]
  | inr e => rw [max_eq_right (neg_nonpos.mpr e), max_eq_left e, add_zero]

theorem work_split (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) (p : Lattice) :
    (∫ q in r..t, out (u q) {p}) + (∫ q in t..T, out (u q) {p}) =
      ∫ q in r..T, out (u q) {p} := by
  have first : IntervalIntegrable (fun q => out (u q) {p}) volume r t :=
    (integrable h hr {p}).mono_set (by
      rw [uIcc_of_le hr.2.le, uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2.le)
  exact intervalIntegral.integral_add_adjacent_intervals first
    (integrable h ⟨hr.1.trans ht.1,ht.2⟩ {p})

theorem split_row (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) (p : Lattice) :
    gain u r t p + gain u t T p - gain u r T p =
      receivedThenSent u r t T p + sentThenReceived u r t T p := by
  unfold receivedThenSent sentThenReceived gain loss
  rw [← work_split h hr ht p]
  generalize (∫ q in r..t, out (u q) {p}) = x
  generalize (∫ q in t..T, out (u q) {p}) = y
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem received_eq (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) (p : Lattice) :
    receivedThenSent u r t T p = loss u t T p - min (loss u r T p) (loss u t T p) := by
  unfold receivedThenSent gain loss
  rw [← work_split h hr ht p]
  generalize (∫ q in r..t, out (u q) {p}) = x
  generalize (∫ q in t..T, out (u q) {p}) = y
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem received_sum (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) :
    HasSum (receivedThenSent u r t T)
      (TerminalMass.gap u g s T + score u t T -
        ∑' p, min (loss u r T p) (loss u t T p)) := by
  have st : t ∈ Ico s T := ⟨hr.1.trans ht.1,ht.2⟩
  have sm := Summable.of_nonneg_of_le
    (fun p => le_min (loss_nn u r T p) (loss_nn u t T p))
    (fun _ => min_le_left ..) (losses_unweighted h hr)
  rw [← total_loss h st]
  exact ((losses_unweighted h st).hasSum.sub sm.hasSum).congr_fun
    (received_eq h hr ht)

theorem reverse_summable (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) :
    Summable (sentThenReceived u r t T) :=
  Summable.of_nonneg_of_le (fun _ => le_min (loss_nn ..) (gain_nn ..))
    (fun _ => min_le_right ..) (gains h ⟨hr.1.trans ht.1,ht.2⟩)

theorem extra_eq (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) :
    extra u r t T = TerminalMass.gap u g s T + score u t T -
      (∑' p, min (loss u r T p) (loss u t T p)) + ∑' p, sentThenReceived u r t T p := by
  have st : t ∈ Ico s T := ⟨hr.1.trans ht.1,ht.2⟩
  have parts := (received_sum h hr ht).add (reverse_summable h hr ht).hasSum
  have a : HasSum (gain u r t) (score u r t) := by
    apply Summable.hasSum
    have rem := (parts.summable.add (gains h hr)).sub (gains h st)
    refine rem.congr fun p => ?_
    rw [← split_row h hr ht p]
    ring
  have full := (a.add (gains h st).hasSum).sub (gains h hr).hasSum
  exact full.unique (parts.congr_fun (split_row h hr ht))

theorem received_limit (h : Run u g s T) (hr : r ∈ Ico s T) :
    Tendsto (fun t => ∑' p, receivedThenSent u r t T p) (𝓝[<] T)
      (𝓝 (TerminalMass.gap u g s T)) := by
  have ol : Tendsto (fun t => ∑' p, min (loss u r T p) (loss u t T p)) (𝓝[<] T) (𝓝 0) := by
    have lim := tendsto_tsum_of_dominated_convergence
      (f := fun t p => min (loss u r T p) (loss u t T p)) (g := fun _ => (0:ℝ))
      (losses_unweighted h hr) (fun p => by
        simpa only [min_eq_right (loss_nn u r T p)] using
          (tendsto_const_nhds (x := loss u r T p)).min (loss_late h p))
      (Eventually.of_forall fun t p => by
        rw [Real.norm_of_nonneg (le_min (loss_nn ..) (loss_nn ..))]
        exact min_le_left ..)
    simpa using lim
  have lim := ((tendsto_const_nhds (x := TerminalMass.gap u g s T)).add (late h)).sub ol
  rw [add_zero,sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hr.2] with t ht
  exact (received_sum h hr ht).tsum_eq.symm

/-- One opportunity to change roles, at a single date for all rows. -/
theorem extra_limit (h : Run u g s T) (hr : r ∈ Ico s T) :
    Tendsto (fun t => extra u r t T) (𝓝[<] T) (𝓝 (TerminalMass.gap u g s T)) := by
  have rev : Tendsto (fun t => ∑' p, sentThenReceived u r t T p) (𝓝[<] T) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (late h)
      (Eventually.of_forall fun _ => tsum_nonneg fun _ => le_min (loss_nn ..) (gain_nn ..)) ?_
    filter_upwards [Ico_mem_nhdsLT hr.2] with t ht
    exact (reverse_summable h hr ht).tsum_le_tsum (fun _ => min_le_right ..)
      (gains h ⟨hr.1.trans ht.1,ht.2⟩)
  have lim := (received_limit h hr).add rev
  rw [add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hr.2] with t ht
  rw [extra_eq h hr ht, (received_sum h hr ht).tsum_eq]

end
end APulso.CutFlow
