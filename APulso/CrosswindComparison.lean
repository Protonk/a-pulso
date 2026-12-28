import APulso.CrosswindAxes
import APulso.CrosswindSum
import APulso.CrosswindRate

/-! Changing only the phase of a horizontal wave can decide whether a
common vertical kick is ever visible to pairwise comparisons. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Set Filter
open Complex (I)
open scoped Topology
noncomputable section

theorem same_kick (s : ℝ) (a : ℂ) :
    (state (1+s*I) a).val - (state (s*I) a).val = (state 1 0).val - (state 0 0).val := by
  rw [state_add]
  have h : (state 1 a).val - (state 0 a).val = (state 1 0).val - (state 0 0).val := by
    funext k
    simp only [Pi.sub_apply,atRow,add_sub_add_right_eq_sub]
  rw [← h]
  abel

private theorem horizontal (α a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    run α a t (H 1) 0 = run 0 a t (H 1) 0 := by
  exact sub_eq_zero.mp ((vertical α a ht).first _)

theorem split_effect (x s : ℝ) {a : ℂ} (ha : a.re = 0) {t : ℝ} (ht : 0 ≤ t) :
    effect (x+s*I) a t = effect x a t + effect (s*I) a t := by
  have add (k : Lattice) : run (x+s*I) a t k 2 = run x a t k 2 + run (s*I) a t k 2 := by
    have h : run (x+s*I) a t = run x a t + run (s*I) a t - run 0 a t := coast_add x _ a ht
    have z : run 0 a t k 2 = 0 := (base a ht).flat k
    rw [h,Pi.sub_apply,PiLp.sub_apply,z,sub_zero]
    rfl
  obtain ⟨h₁,h₂,h₃⟩ := real_axis x ha ht
  obtain ⟨g₁,g₂⟩ := imag_axis s ha ht
  change (run x a t (V 0) 2).im = 0 at h₁
  change (run x a t target 2).re = 0 at h₂
  change (run x a t (H 1) 0).im = 0 at h₃
  change (run (s*I) a t (V 0) 2).re = 0 at g₁
  change (run (s*I) a t target 2).im = 0 at g₂
  rw [horizontal _ _ ht] at h₃
  simp only [effect,add,horizontal _ a ht]
  simp [Complex.mul_re,Complex.mul_im,h₁,h₂,h₃,g₁,g₂]
  ring

theorem hidden {a : ℂ} (ha : a.re = 0) (r s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    disclosure a r s t = 0 := by
  have h (x : ℝ) : effect (1+x*I) a t = effect 1 a t + effect (x*I) a t := by
    simpa using split_effect 1 x ha ht
  rw [disclosure,h,h,add_sub_add_left_eq_sub,sub_self]

theorem private_iff (a : ℂ) {r s : ℝ} (diff : r ≠ s) :
    (∀ t : ℝ, 0 ≤ t → disclosure a r s t = 0) ↔ a.re = 0 := by
  refine ⟨fun h => by_contra fun ha => ?_,fun ha t ht => hidden ha r s ht⟩
  obtain ⟨t,ht,ne⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (separates ha diff)).exists
  exact ne (h t (le_of_lt ht))

end
end APulso.Crosswind
