import APulso.LineOutput

/-! Selecting ordered products in one direction. A small product may
count, but it must pay a fixed fraction of the squares of BOTH inputs. -/

namespace APulso.LineMatch
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Finset LineOutput
open scoped Classical
noncomputable section

abbrev Test := CVec →L[ℝ] ℝ

variable {f : Test} {x : Coeffs} {k : Lattice} {F : Finset Lattice} {M δ : ℝ}

theorem test_bound (hf : ‖f‖ ≤ 1) (z : CVec) : |f z| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact (f.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hf)

/-- Both squares belong to the very pair used by the equation. -/
def pair (x : Coeffs) (k p : Lattice) := ‖x p‖^2 + ‖x (k-p)‖^2

def Aligned (x : Coeffs) (k : Lattice) (f : Test) (c : ℝ) (p : Lattice) : Prop :=
  c * length k * pair x k p < f (term x k p)

theorem pair_sum (v : State) (k : Lattice) (F : Finset Lattice) :
    ∑ p ∈ F, pair v.val k p ≤ 2 * energy v := by
  have a := LineSupply.energy_sum v
  have b : HasSum (fun p => ‖v.val (k-p)‖^2) (energy v) :=
    (Equiv.subLeft k).hasSum_iff.mpr a
  rw [two_mul]
  exact ((a.add b).summable.sum_le_tsum F (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
    (a.add b).tsum_eq

/-- Keep just the pairs whose signed contribution exceeds a fixed
fraction of their combined square, losing at most δ|k|/4. -/
theorem select (v : State) (hv : energy v ≤ M) (hd : 0 < δ)
    (large : 3*δ/4 * length k < ∑ p ∈ F, f (term v.val k p)) :
    ∃ G ⊆ F, (∀ p ∈ G, Aligned v.val k f (δ / (8*(M+1))) p) ∧
      δ/2 * length k < ∑ p ∈ G, f (term v.val k p) := by
  let c := δ / (8*(M+1))
  let good := Aligned v.val k f c
  let B := F.filter fun p => ¬good p
  have nn : 0 ≤ M := (energy_nn v).trans hv
  have ck : 0 ≤ c * length k := mul_nonneg (by unfold c; positivity) (norm_nonneg _)
  have discarded : (∑ p ∈ B, f (term v.val k p)) ≤ δ/4 * length k := by
    calc
      _ ≤ ∑ p ∈ B, c * length k * pair v.val k p :=
        sum_le_sum fun _ hp => le_of_not_gt (mem_filter.mp hp).2
      _ = c * length k * ∑ p ∈ B, pair v.val k p := (mul_sum ..).symm
      _ ≤ c * length k * (2*(M+1)) := mul_le_mul_of_nonneg_left
        ((pair_sum v k B).trans (by linarith only [hv])) ck
      _ = _ := by
        have ne : M+1 ≠ 0 := by positivity
        unfold c
        field_simp
        ring
  refine ⟨F.filter good,filter_subset _ _,fun _ hp => (mem_filter.mp hp).2,?_⟩
  rw [← sum_filter_add_sum_filter_not F good] at large
  unfold B at discarded
  linarith only [large,discarded]

/-- The two amplitudes are comparable, even when their sum is small. -/
theorem comparable {c : ℝ} (v : State) (hf : ‖f‖ ≤ 1) (hc : 0 ≤ c)
    {p : Lattice} (a : Aligned v.val k f c p) :
    c * ‖v.val p‖ < ‖v.val (k-p)‖ ∧ c * ‖v.val (k-p)‖ < ‖v.val p‖ := by
  have big := lt_of_lt_of_le a ((le_abs_self _).trans ((test_bound hf _).trans (bound v k p)))
  rw [mul_right_comm] at big
  have e := lt_of_mul_lt_mul_right big (show 0 ≤ length k from norm_nonneg _)
  rw [pair,mul_add] at e
  constructor
  · apply lt_of_mul_lt_mul_right _ (norm_nonneg (v.val p))
    rw [mul_assoc,← sq,mul_comm ‖v.val (k-p)‖]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) e
  · apply lt_of_mul_lt_mul_right _ (norm_nonneg (v.val (k-p)))
    rw [mul_assoc,← sq]
    exact lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) e

end
end APulso.LineMatch
