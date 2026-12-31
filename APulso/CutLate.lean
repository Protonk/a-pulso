import APulso.CutLoss
import APulso.CutLimit

/-! Net gains disappear in total as the starting date approaches T.
Only the fixed trace and the integrable heat and force payments
enter the common bound on the rows. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

theorem gains (h : Run u g s T) (hr : r ∈ Ico s T) : Summable (gain u r T) :=
  Summable.of_nonneg_of_le (gain_nn u r T) (fun _ => max_le (neg_le_abs _) (abs_nonneg _))
    (rows h hr).summable.abs

theorem losses_unweighted (h : Run u g s T) (hr : r ∈ Ico s T) : Summable (loss u r T) :=
  Summable.of_nonneg_of_le (loss_nn u r T) (fun _ => max_le (le_abs_self _) (abs_nonneg _))
    (rows h hr).summable.abs

theorem row_late (h : Run u g s T) (p : Lattice) :
    Tendsto (fun t => ∫ q in t..T, out (u q) {p}) (𝓝[<] T) (𝓝 0) := by
  have int := integrable h ⟨le_rfl,h.lt⟩ {p}
  have c := intervalIntegral.continuousOn_primitive_interval' int right_mem_uIcc
  rw [uIcc_of_le h.lt.le] at c
  have lim := (c T (right_mem_Icc.mpr h.lt.le)).mono_left
    (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT h.lt))
  simpa only [intervalIntegral.integral_same,neg_zero,← intervalIntegral.integral_symm T] using lim.neg

theorem gain_late (h : Run u g s T) (p : Lattice) :
    Tendsto (fun t => gain u t T p) (𝓝[<] T) (𝓝 0) := by
  simpa only [gain, neg_zero, max_self] using (row_late h p).neg.max (tendsto_const_nhds (x := (0:ℝ)))

theorem loss_late (h : Run u g s T) (p : Lattice) :
    Tendsto (fun t => loss u t T p) (𝓝[<] T) (𝓝 0) := by
  simpa only [loss, max_self] using (row_late h p).max (tendsto_const_nhds (x := (0:ℝ)))

/-- Heat dissipation plus the absolute work of the force at one row. -/
def payment (v w : State) (p : Lattice) : ℝ :=
  2 * profile 1 v.val p ^ 2 + 2 * |inner ℝ (v.val p) (w.val p)|

/-- Each row contributes a nonnegative payment. -/
theorem payment_nn (v w : State) (p : Lattice) : 0 ≤ payment v w p :=
  add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg zero_le_two (abs_nonneg _))

/-- The heat and force payment is integrable up to the terminal date. -/
theorem payment_integrable (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    IntervalIntegrable (fun q => payment (u q) (g q) p) volume r T := by
  have heat := heat_integrable h hr {p}
  have force := force_integrable h hr {p}
  simp only [Finset.sum_singleton] at heat force
  exact (heat.const_mul 2).add (force.abs.const_mul 2)

private theorem payment_sum (v w : State) (F : Finset Lattice) :
    (∑ p ∈ F, payment v w p) ≤ 2 * Brocot.slopeSize v + energy v + energy w := by
  have e (x : State) : (∑ p ∈ F, ‖x.val p‖^2) ≤ energy x :=
    ((LineSupply.energy_sum x).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq
      (LineSupply.energy_sum x).tsum_eq
  have a := Brocot.squares v 1 (by decide)
  have heat : (∑ p ∈ F, profile 1 v.val p ^ 2) ≤ Brocot.slopeSize v :=
    (a.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq a.tsum_eq
  refine le_trans ?_ (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left heat zero_le_two) (e v)) (e w))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  unfold payment
  linarith only [abs_real_inner_le_norm (v.val p) (w.val p),
    sq_nonneg (‖v.val p‖ - ‖w.val p‖)]

/-- The payments on the full interval give a fixed summable list. -/
theorem paid (h : Run u g s T) :
    Summable (fun p => ∫ q in s..T, payment (u q) (g q) p) := by
  have int := LineWork.allowance_integrable h 0
  simp only [add_zero] at int
  refine summable_of_sum_le (c := ∫ q in s..T,
    (2 * Brocot.slopeSize (u q) + energy (u q) + energy (g q)))
    (fun p => intervalIntegral.integral_nonneg h.lt.le (fun _ _ => payment_nn ..)) (fun F => ?_)
  let f (p : Lattice) (q : ℝ) := payment (u q) (g q) p
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume s T :=
    payment_integrable h ⟨le_rfl,h.lt⟩ p
  have all : IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume s T := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  exact (intervalIntegral.integral_finsetSum each).symm.le.trans
    (intervalIntegral.integral_mono_on h.lt.le all int (fun _ _ => payment_sum ..))

/-- The full payment bounds the difference between signed outward
work and the decrease in the row's energy, for every attained start. -/
theorem balance_error_le (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    |(∫ q in r..T, out (u q) {p}) - (‖(u r).val p‖^2 - ‖trace u T p‖^2)| ≤
      ∫ q in s..T, payment (u q) (g q) p := by
  refine le_trans ?_ (intervalIntegral.integral_mono_interval hr.1 hr.2.le le_rfl
    (Eventually.of_forall fun _ => payment_nn ..) (payment_integrable h ⟨le_rfl,h.lt⟩ p))
  have heat := heat_integrable h hr {p}
  have force := force_integrable h hr {p}
  rw [balance h hr {p}]
  simp only [Finset.sum_singleton, payment] at heat force ⊢
  rw [sub_right_comm, add_sub_cancel_left,
    intervalIntegral.integral_add (heat.const_mul 2) (force.abs.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (mul_nonneg zero_le_two
    (intervalIntegral.integral_nonneg hr.2.le fun _ _ => sq_nonneg _)), add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs hr.2.le) zero_le_two)

/-- One trace square and the full payment bound this row's gain
for every attained start. -/
theorem gain_le (h : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    gain u r T p ≤ ‖trace u T p‖ ^ 2 + ∫ q in s..T, payment (u q) (g q) p := by
  refine max_le ?_ (add_nonneg (sq_nonneg _)
    (intervalIntegral.integral_nonneg h.lt.le fun _ _ => payment_nn ..))
  linarith only [(abs_le.mp (balance_error_le h hr p)).1, sq_nonneg ‖(u r).val p‖]

/-- The sum of gains vanishes even if the limiting energy
exceeds the mass of the trace. -/
theorem late (h : Run u g s T) :
    Tendsto (fun t => ∑' p, gain u t T p) (𝓝[<] T) (𝓝 0) := by
  have sm := (LineDefect.trace_sum h).summable.add (paid h)
  have lim := tendsto_tsum_of_dominated_convergence (f := fun t => gain u t T)
    (g := fun _ => 0) sm (gain_late h) (by
      filter_upwards [Ico_mem_nhdsLT h.lt] with t ht p
      rw [Real.norm_of_nonneg (gain_nn ..)]
      exact gain_le h ht p)
  simpa using lim

end
end APulso.CutFlow
