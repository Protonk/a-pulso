import APulso.LineBudget
import APulso.LineScale
import APulso.LineSupply

/-! The nonlinear contribution to the derivative of each row square.
A set of at most C R² rows per band has an absolute bound, even
if the set is picked separately at every date. -/

namespace APulso.LineWork
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl LineScale LineSupply Filter Finset
open scoped InnerProductSpace
noncomputable section

def work (v : State) (p : Lattice) :=
  2 * inner ℝ (v.val p) (bilinear v.val v.val p)

/-- A bound on the squared source at one output pays for its work
after charging one copy of the squared slope there. -/
theorem charge (v : State) (p : Lattice) (pos : 0 < length p) {b : ℝ}
    (bound : ‖bilinear v.val v.val p‖ ^ 2 ≤ length p ^ 2 * b) :
    |work v p| ≤ profile 1 v.val p ^ 2 + b := by
  rw [work, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  simp only [profile,pow_one]
  linarith only [bound, sq_nonneg (length p ^ 2 * ‖v.val p‖ - ‖bilinear v.val v.val p‖)]

private theorem row (v : State) (p : Lattice) (n : ℕ)
    (lo : (2:ℝ)^n ≤ length p) (hi : length p < 2*(2:ℝ)^n) :
    |work v p| - profile 1 v.val p ^ 2 ≤ 16 * energy v * high n v := by
  have pos : 0 < length p := lt_of_lt_of_le (by positivity) lo
  have b := LineSupply.nonlinear n v p lo hi
  rw [Nat.mul_comm 2 n,pow_mul] at b
  have sq := pow_le_pow_left₀ (by positivity) lo 2
  have bound := b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ) ≤ 16)) (energy_nn _)) (high_nn _ _))
  rw [sub_le_iff_le_add, add_comm]
  exact charge v p pos (bound.trans_eq (by ring))

private theorem shell (v : State) {C : ℝ} {F : Finset Lattice} (thin : Thin C F) (n : ℕ) :
    ∑ p ∈ band F n, (|work v p| - profile 1 v.val p ^ 2) ≤
      16 * C * energy v * ((2:ℝ)^(2*n) * high n v) := by
  refine (sum_le_sum fun p hp =>
    row v p n (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have nn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (energy_nn v)) (high_nn n v)
  exact (mul_le_mul_of_nonneg_right (thin n) nn).trans_eq (by ring)

/-- Charge the incoming work to one common sum of high input
energies. Only the chosen output rows must obey the counting bound. -/
theorem sparse (v : State) {C : ℝ} (hc : 0 ≤ C) {F : Finset Lattice} (thin : Thin C F) :
    ∑ p ∈ F, |work v p| ≤ (1 + 128*C*energy v) * Brocot.slopeSize v := by
  have cut : (∑ p ∈ F, |work v p|) = ∑ p ∈ F.erase 0, |work v p| := by
    by_cases zero : 0 ∈ F
    · rw [sum_erase_eq_sub zero]
      simp [work, v.property.1.1]
    rw [erase_eq_of_notMem zero]
  let S := F.erase 0
  have low (p) (hp : p ∈ S) : 1 ≤ length p := frequency_gap (mem_erase.mp hp).1
  have large : ∀ᶠ m : ℕ in atTop, ∀ p ∈ S, length p < (2:ℝ)^m := by
    exact (eventually_all_finset S).mpr fun p _ =>
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually (eventually_gt_atTop _)
  obtain ⟨m,top⟩ := large.exists
  have first : ∑ p ∈ S, profile 1 v.val p ^ 2 ≤ Brocot.slopeSize v := by
    have all := Brocot.squares v 1 (by decide)
    exact (all.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq all.tsum_eq
  have pay : ∑ p ∈ S, (|work v p| - profile 1 v.val p ^ 2) ≤
      16*C*energy v * (8*Brocot.slopeSize v) := by
    rw [SquarePartition.partition length _ S low top]
    have sub : Thin C S := thin.mono (erase_subset 0 F)
    refine (sum_le_sum fun n _ => shell v sub n).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (LineBudget.pay _ _)
      (mul_nonneg (mul_nonneg (by norm_num) hc) (energy_nn _))
  rw [sum_sub_distrib] at pay
  rw [cut]
  change (∑ p ∈ S, |work v p|) ≤ _
  linarith only [first,pay]

end
end APulso.LineWork
