import APulso.LineSignal

/-! Group the two orders of a split before testing it. Fourier
reality places the two input lengths on neighboring positions of
one arithmetic progression with step k. -/

namespace APulso.LineLink
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows LineMatch LineOutput
open LineDefect (proj parallel factor term_sum trace_sum)
noncomputable section

def link (x : Coeffs) (k : Lattice) (f : Test) (p : Lattice) :=
  f (term x k p + term x k (k-p))

theorem swap (x : Coeffs) (k : Lattice) (f : Test) (p : Lattice) :
    link x k f (k-p) = link x k f p := by
  rw [link, link, sub_sub_cancel, add_comm]

theorem reverse (v : State) (k p : Lattice) : ‖v.val (k-p)‖ = ‖v.val (p-k)‖ := by
  simpa only [neg_sub] using Brocot.mirror_norm v.property.1 (p-k)

private theorem projected {x : Coeffs} (a : admissible x) (k p : Lattice) :
    ‖term x k p‖ ≤ length k * (‖x p - proj k (x p)‖ * ‖proj k (x (k-p))‖) := by
  change ‖proj k (advectTerm x x k p)‖ ≤ _
  rw [advectTerm, map_smul, norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (factor a k p) (norm_nonneg _)

/-- Each input provides its parallel component in one order and its
perpendicular component in the other. Apply Cauchy in two coordinates. -/
private theorem components (k : Lattice) (a b : CVec) :
    ‖a - proj k a‖ * ‖proj k b‖ + ‖b - proj k b‖ * ‖proj k a‖ ≤ ‖a‖ * ‖b‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sub_eq_iff_eq_add.mp (parallel k a), sub_eq_iff_eq_add.mp (parallel k b)]
  linarith only [sq_nonneg (‖a - proj k a‖ * ‖b - proj k b‖ - ‖proj k a‖ * ‖proj k b‖)]

theorem pair_bound {x : Coeffs} (a : admissible x) (k p : Lattice) :
    ‖term x k p‖ + ‖term x k (k-p)‖ ≤ length k * (‖x p‖ * ‖x (k-p)‖) := by
  refine (add_le_add (projected a k p) (projected a k (k-p))).trans ?_
  rw [sub_sub_cancel, ← mul_add]
  exact mul_le_mul_of_nonneg_left (components k _ _) (norm_nonneg _)

theorem bound (v : State) (k p : Lattice) {f : Test} (hf : ‖f‖ ≤ 1) :
    link v.val k f p ≤ length k * (‖v.val p‖ * ‖v.val (p-k)‖) := by
  rw [← reverse v k p]
  exact (le_abs_self _).trans ((test_bound hf _).trans
    ((norm_add_le _ _).trans (pair_bound v.property.1 k p)))

private theorem twice {x : Coeffs} {k : Lattice}
    (a : HasSum (term x k) (bilinear x x k)) (f : Test) :
    HasSum (link x k f) (2 * f (bilinear x x k)) := by
  have total := f.hasSum (a.add ((Equiv.subLeft k).hasSum_iff.mpr a))
  rw [map_add, ← two_mul] at total
  exact total

/-- Each order appears twice when summing the links over all p. -/
theorem full (v : State) (k : Lattice) (f : Test) :
    HasSum (link v.val k f) (2 * f (bilinear v.val v.val k)) :=
  twice (term_sum v.property.1 (LineSupply.energy_sum v) k) f

theorem limit {u g : ℝ → State} {s T : ℝ} (h : Run u g s T) (k : Lattice) (f : Test) :
    HasSum (link (trace u T) k f) (2 * f (bilinear (trace u T) (trace u T) k)) :=
  twice (term_sum h.admissible (trace_sum h) k) f

end
end APulso.LineLink
