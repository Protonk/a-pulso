import APulso.LinePath
import APulso.LineSine
import APulso.LineLink

/-! A signed test of the two orders together. If the paths of
successful links are short, their total is bounded using only the
squares at the vertices actually touched. -/

namespace APulso.LinePath
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Finset LineMatch LineLink
open scoped Classical
noncomputable section

variable {F P : Finset Lattice} {k : Lattice} {h : ℕ} {f : Test} {c ε M : ℝ}

def Good (x : Coeffs) (k : Lattice) (f : Test) (c : ℝ) (p : Lattice) : Prop :=
  c * length k * pair x k p < link x k f p

/-- Keep the upper endpoint of each run of h links. -/
def ends (k : Lattice) (h : ℕ) (F : Finset Lattice) := F.filter (Chain k h F)

private theorem shorter (k : Lattice) (hh : 0 < h) (F : Finset Lattice) :
    ∀ p, ¬Chain k h (F \ ends k h F) p := by
  intro p chain
  have hp : p ∈ F \ ends k h F := by simpa using chain 0 hh
  exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,
    fun j hj => (mem_sdiff.mp (chain j hj)).1⟩)

private theorem charge (v : State) (sub : ∀ p ∈ F, p ∉ P ∧ p-k ∉ P) :
    (∑ p ∈ F ∪ F.image (· - k), ‖v.val p‖^2) ≤ TerminalMass.tail v.val P := by
  have disj : Disjoint (F ∪ F.image (· - k)) P := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_union.mp hp with a|b
    · exact (sub p a).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp b
    exact (sub q hq).2
  have sx := LineSupply.energy_sum v
  have all := (sx.summable.sum_le_tsum ((F ∪ F.image (· - k)) ∪ P)
    (fun _ _ => sq_nonneg _)).trans_eq sx.tsum_eq
  rw [sum_union disj] at all
  rw [LineDefect.rest sx]
  exact le_sub_iff_add_le.mpr all

theorem short (v : State) (hh : 0 < h) (hf : ‖f‖ ≤ 1) (no : ∀ p, ¬Chain k h F p)
    (sub : ∀ p ∈ F, p ∉ P ∧ p-k ∉ P) :
    ∑ p ∈ F, link v.val k f p ≤ length k * (rate h * TerminalMass.tail v.val P) := by
  obtain ⟨r,_,nn,step⟩ := fraction hh
  refine (sum_le_sum fun p _ => LineLink.bound v k p hf).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((path hh r nn step no (fun p => ‖v.val p‖)).trans
      (mul_le_mul_of_nonneg_left (charge v sub) (rate_bounds hh).1)) (norm_nonneg _)

/-- All endpoints of runs may be removed at once. -/
theorem split (v : State) (hh : 0 < h) (hf : ‖f‖ ≤ 1)
    (sub : ∀ p ∈ F, p ∉ P ∧ p-k ∉ P) :
    (∑ p ∈ F, link v.val k f p) ≤
      length k * (rate h * TerminalMass.tail v.val P) + ∑ p ∈ ends k h F, link v.val k f p := by
  have q := short v hh hf (shorter k hh F)
    (P := P) (fun p hp => sub p (mem_sdiff.mp hp).1)
  have inc : ends k h F ⊆ F := filter_subset _ _
  rw [sum_sdiff_eq_sub inc] at q
  exact sub_le_iff_le_add.mp q

/-- The total signed loss from imposing a local lower bound. -/
theorem loss (v : State) (k : Lattice) (f : Test) (F : Finset Lattice)
    (he : 0 < ε) (hv : energy v ≤ M) :
    ∑ p ∈ F with ¬Good v.val k f (ε/(2*(M+1))) p, link v.val k f p ≤ ε * length k := by
  let c := ε/(2*(M+1))
  let B := F.filter fun p => ¬Good v.val k f c p
  have nn : 0 ≤ M := (energy_nn _).trans hv
  have ck : 0 ≤ c * length k := mul_nonneg (by unfold c; positivity) (norm_nonneg _)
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

end
end APulso.LinePath
