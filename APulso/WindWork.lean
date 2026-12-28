import APulso.MiddleSign
import APulso.ProductionRemoval
import Toromi.OpeningWeightFlow

/-! A whole coefficient history, including its zero input, agrees in two
global coasts. The production costs of deleting its pair have opposite signs. -/

namespace APulso.Interference.MiddleSign
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Set Filter Topology
open scoped InnerProductSpace
noncomputable section

variable (s : Bool) {t : ℝ}

private theorem remainder (ht : 0 ≤ t) :
    Vertical ((coast s t).val - (Slice.breeze (N := 1) one_pos 20 t).val) :=
  Slice.vertical one_pos (Arc.of_coast (live s ht)) (gap s) t (right_mem_Icc.mpr ht)

theorem wind_input (ht : 0 ≤ t) :
    bilinear (coast s t).val (coast s t).val (H 1) = 0 := by
  have dot (p) : inner ℂ (freq (H 1)) ((coast s t).val p) = 0 := by
    have y := (remainder s ht).second p
    simp only [Pi.sub_apply,PiLp.sub_apply,wind_at] at y
    split at y <;> simp [X] at y
    all_goals simp [freq,H,PiLp.inner_apply,Fin.sum_univ_three,y,Matrix.cons_val_two]
  have z (p : Lattice) : advectTerm (coast s t).val (coast s t).val (H 1) p = 0 := by
    have f : freq (H 1 - p) = freq (H 1) - freq p := by
      ext j
      fin_cases j <;> simp [freq]
    simp [advectTerm,f,inner_sub_left,dot,(coast s t).property.1.2.2]
  simp [bilinear,z,projection]

theorem wind_history (ht : 0 ≤ t) :
    (coast s t).val (H 1) = Real.exp (-t) • X 10 ∧ rowWork (coast s t) (H 1) = 0 := by
  refine ⟨?_,by simp [rowWork,wind_input s ht]⟩
  rw [coast,OpeningWeight.duhamel _ _ _ ht (live s ht).2]
  have z : (∫ x in (0:ℝ)..t, Real.exp (-(t-x)*length (H 1)^2) •
      bilinear (coast s x).val (coast s x).val (H 1)) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:CVec)) ?_).trans (by simp)
    intro x hx
    rw [uIcc_of_le ht] at hx
    simp [wind_input s hx.1]
  rw [z,add_zero,H_sq,u,Launch.horizontal]
  simp [launch,wind]

/-- The remaining field is vertical, with all frequencies horizontal. -/
theorem wind_deletion (ht : 0 ≤ t) :
    redistribution (coast s t) (H 1) = production (coast s t) := by
  let v := omitRows (Rows.pair (H 1)) (coast s t)
  have h (k) : v.val k = if k = H 1 ∨ k = -H 1 then 0 else
      ((coast s t).val - (Slice.breeze (N := 1) one_pos 20 t).val) k := by
    simp only [v,omitRows_apply,Rows.pair,Finset.mem_insert,Finset.mem_singleton,
      Pi.sub_apply,wind_at]
    split <;> simp
  have vert : Vertical v.val := by
    constructor
    · intro k hk
      rw [h]
      split
      · rfl
      exact (remainder s ht).plane _ hk
    · intro k
      rw [h]
      split
      · rfl
      exact (remainder s ht).first _
    · intro k
      rw [h]
      split
      · rfl
      exact (remainder s ht).second _
  have zero : production v = 0 := by
    simp [production,Brocot.transfer,vert.bilinear_zero vert.plane]
  rw [redistribution_removal,zero,sub_zero]

theorem wind_signs :
    ∀ᶠ t in 𝓝[≥] (0:ℝ),
      0 < redistribution (coast true t) (H 1) ∧ redistribution (coast false t) (H 1) < 0 := by
  have c (b : Bool) : ContinuousWithinAt (fun x => redistribution (coast b x) (H 1))
      (Ici 0) 0 := by
    apply (redistribution_continuousOn (Arc.of_coast (live b zero_le_one)).regular (H 1)
      0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
    exact Icc_mem_nhdsGE one_pos
  apply ((c true).tendsto.eventually_const_lt _).and ((c false).tendsto.eventually_lt_const _)
  all_goals
    rw [wind_deletion _ le_rfl,coast,PeriodicIVP.flow.initial,(totals _).2.2]
    norm_num

end
end APulso.Interference.MiddleSign
