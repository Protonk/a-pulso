import APulso.RowHistory

/-! The absolute work on one list and every row below a fixed
amplitude envelope. The list may be chosen after inspecting the state. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset
noncomputable section

def coveredWork (u v : State) (M : ℝ) (A : Finset Lattice) (k : Lattice) : ℝ :=
  if k ∈ A ∨ ‖u.val k‖ ≤ M * ‖v.val k‖ then |rowWork u k| else 0

theorem coveredWork_sum (u v : State) (M : ℝ) (A : Finset Lattice) :
    Summable (coveredWork u v M A) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (rowWork_sum_zero u).1.abs <;>
    intro k <;> unfold coveredWork <;> split <;> simp

theorem coveredWork_bound {u : State} (v : State) {M E : ℝ} (hM : 0 ≤ M)
    (e : energy u ≤ E) {K : ℕ} {A : Finset Lattice} (size : A.card ≤ K) :
    (∑' k, coveredWork u v M A k) ≤
      2 * Real.sqrt E * (M * wiener v.val + Real.sqrt (K * E)) * Real.sqrt (slopeSize u) := by
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have ep := (energy_nn u).trans e
  let C := 2 * Real.sqrt E * Real.sqrt (slopeSize u)
  have cp : 0 ≤ C := by unfold C; positivity
  have bound (k : Lattice) : |rowWork u k| ≤ C * ‖u.val k‖ := by
    have h : ‖bilinear u.val u.val k‖ ≤ C := by
      apply le_of_sq_le_sq _ cp
      unfold C
      rw [mul_pow,mul_pow,Real.sq_sqrt y, Real.sq_sqrt ep]
      exact (full_bound u k).trans (by norm_num; gcongr)
    rw [mul_comm]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
  have hs : HasSum (fun k => ‖u.val k‖ ^ 2) (energy u) := by
    simpa [profile,energy_eq] using squares u 0 (by decide)
  have list : (∑ k ∈ A, ‖u.val k‖) ≤ Real.sqrt (K * E) := by
    have cs := abs_list (fun k => ‖u.val k‖) A
    simp only [abs_norm] at cs
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    exact cs.trans (mul_le_mul (Nat.cast_le.mpr size)
      (((hs.summable.sum_le_tsum A fun _ _ => sq_nonneg _).trans hs.tsum_eq.le).trans e)
      (by positivity) (by positivity))
  have mask : HasSum (fun k => if k ∈ A then ‖u.val k‖ else 0) (∑ k ∈ A, ‖u.val k‖) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := A) (fun k _ => hasSum_ite_eq k ‖u.val k‖)
  have vSum : HasSum (fun k => ‖v.val k‖) (wiener v.val) :=
    (summable_masses v.property.1.1
      (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.1.hasSum
  apply le_trans _ (show C * (M * wiener v.val + (∑ k ∈ A, ‖u.val k‖)) ≤ _ from
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl list) cp).trans_eq (by unfold C; ring))
  apply hasSum_le _ (coveredWork_sum u v M A).hasSum (((vSum.mul_left M).add mask).mul_left C)
  intro k
  unfold coveredWork
  split
  · apply (bound k).trans
    apply mul_le_mul_of_nonneg_left _ cp
    rcases ‹_ ∨ _› with h|h
    · rw [if_pos h]; exact le_add_of_nonneg_left (by positivity)
    · exact h.trans (le_add_of_nonneg_right (by split <;> positivity))
  · split <;> positivity

end
end APulso.Brocot
