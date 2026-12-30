import APulso.CutRadialInput

/-! A transfer across the ball of radius 2n must be paid for by heat
outside the ball of radius n. All destinations beyond the cut count. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Brocot Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

private theorem source_count {n : ℕ} (hn : 0 < n) :
    Real.sqrt (ball (2*n)).card ≤ 12 * Real.sqrt n * (2*n) := by
  have count : (ball (2*n)).card ≤ (5*n)^3 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_cube]
    exact Nat.pow_le_pow_left (by omega) 3
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, (Nat.cast_le.mpr count).trans ?_⟩
  push_cast
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  linarith only [show 0 ≤ (n : ℝ)^3 by positivity]

/-- All charges on a finite list of distant destinations can be paid
from one tail of the squared slope. -/
theorem far_price (v : State) (n : ℕ) (G : Finset Lattice)
    (far : ∀ q ∈ G, (2:ℝ)*n ≤ length q) :
    (∑ q ∈ G, price v q) ≤ (1 + 2 * energy v) * hot v n := by
  simp only [price, sum_add_distrib, add_mul, one_mul]
  have hi : ∀ q ∈ G, (n:ℝ) ≤ length q := fun q hq =>
    le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (far q hq)
  exact add_le_add (hot_boundary v n G hi) (input_tail v n G far)

/-- The instantaneous outward transfer is signed. We can pay for
both signs before passing to all destinations. -/
theorem radial_now (v : State) {n : ℕ} (hn : 0 < n) :
    |out v (ball (2*n))| ≤ 12 * (1 + 2 * energy v) * Real.sqrt n * hot v n := by
  apply le_of_tendsto (arrive v (ball (2*n))).abs
  filter_upwards [eventually_ge_atTop (ball (2*n))] with I hi
  let G := I \ ball (2*n)
  have far (q) (hq : q ∈ G) : (2:ℝ)*n ≤ length q := by
    have ext := (mem_sdiff.mp hq).2
    rw [mem_ball, not_lt] at ext
    push_cast at ext
    exact ext
  have size (q) (hq : q ∈ G) :
      Real.sqrt (ball (2*n)).card ≤ 12 * Real.sqrt n * length q :=
    (source_count hn).trans (mul_le_mul_of_nonneg_left (far q hq) (by positivity))
  rw [cancel v (show ball (2*n) ⊆ I from hi)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (fun q hq => (abs_sum_le_sum_abs ..).trans
    (pay v q (by positivity) (size q hq)))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (far_price v n G far) (by positivity)).trans_eq ?_
  ring

theorem radial_bound {u g : ℝ → State} {s T r : ℝ}
    (h : Run u g s T) (hr : r ∈ Set.Ico s T) {n : ℕ} (hn : 0 < n) :
    |flux u r T (2*n)| ≤
      12 * (1 + 2 * RelayLate.reserve (u s) g s T) * Real.sqrt n * heatTail u r T n := by
  unfold flux heatTail
  rw [← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hr.2.le).trans
  apply intervalIntegral.integral_mono_on_of_le_Ioo hr.2.le (integrable h hr _).abs
    ((hot_integrable h hr n).const_mul _)
  intro t ht
  refine (radial_now (u t) hn).trans ?_
  have nn := hot_nn (u t) n
  have en := h.energy_le ⟨hr.1.trans ht.1.le,ht.2⟩
  gcongr

end
end APulso.CutFlow
