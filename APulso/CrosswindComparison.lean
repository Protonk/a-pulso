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

theorem split_effect (x s : ℝ) {a : ℂ} (ha : a.re = 0) {t : ℝ} (ht : 0 ≤ t) :
    effect (x+s*I) a t = effect x a t + effect (s*I) a t := by
  have sym (y : ℝ) : FourierFlip.Fixed 2 2 (state y a) ∧
      FourierFlip.Fixed 0 2 (state (y*I) a) := by
    simpa [show (a.im:ℂ)*I = a from Complex.ext (by simp [ha]) (by simp)] using
      axis_symmetries y a.im
  exact (family a).split_effect x (s*I) (sym x).1 (sym s).2 ht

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
