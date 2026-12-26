import APulso.Prepare
import APulso.Release

/-! Wait at rest before preparation so that different experiments
share a common release time. Waiting adds no cost or action. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.Sobolev Set
noncomputable section

variable {T H : ℝ} {v : ℝ → State}

private def wait (T : ℝ) (v : ℝ → State) := release T (fun _ => Modes.still) v

private theorem waiting (init : v 0 = Modes.still) {t : ℝ} (ht : t ≤ T) :
    wait T v t = Modes.still :=
  release_left (u := fun _ => Modes.still) init.symm ht

private theorem waited {t : ℝ} (ht : T ≤ t) : wait T v t = v (t-T) :=
  release_right _ _ ht

private theorem wait_cont {E : Type*} [TopologicalSpace E] {p : State → E}
    (init : v 0 = Modes.still) (ht : 0 ≤ T) (le : T ≤ H)
    (cv : ContinuousOn (fun t => p (v t)) (Icc 0 (H-T))) :
    ContinuousOn (fun t => p (wait T v t)) (Icc 0 H) := by
  rw [← Icc_union_Icc_eq_Icc ht le]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
  · exact (continuousOn_const (c := p Modes.still)).congr fun _ hs =>
      congrArg p (waiting init hs.2)
  · have shift : MapsTo (fun t => t-T) (Icc T H) (Icc 0 (H-T)) :=
      fun _ hs => ⟨sub_nonneg.mpr hs.1,sub_le_sub_right hs.2 _⟩
    exact (cv.comp (by fun_prop) shift).congr fun _ hs => congrArg p (waited hs.1)

private theorem wait_integral (p : State → ℝ) (empty : p Modes.still = 0)
    (init : v 0 = Modes.still) (ht : 0 ≤ T) (le : T ≤ H)
    (cv : ContinuousOn (fun t => p (v t)) (Icc 0 (H-T))) :
    (∫ t in 0..H, p (wait T v t)) = ∫ t in 0..H-T, p (v t) := by
  have c := wait_cont init ht le cv
  have first : (∫ t in 0..T, p (wait T v t)) = ∫ _ in (0:ℝ)..T, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun _ hs => (congrArg p (waiting init hs.2)).trans empty
  have second : (∫ t in T..H, p (wait T v t)) = ∫ t in T..H, p (v (t-T)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le le]
    exact fun _ hs => congrArg p (waited hs.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
        ((c.mono (Icc_subset_Icc_right le)).intervalIntegrable_of_Icc ht)
        ((c.mono (Icc_subset_Icc_left ht)).intervalIntegrable_of_Icc le),
    first,second,intervalIntegral.integral_zero,zero_add,
    intervalIntegral.integral_comp_sub_right (fun t => p (v t)),sub_self]

private theorem rest_arc (T : ℝ) :
    Arc (fun _ => Modes.still) (fun _ => Modes.still.val) 0 T := by
  refine ⟨continuousOn_const,fun t _ k => ?_⟩
  have zero : vectorField 1 0 = 0 := by simpa using Transfer.vectorField_scale Modes.still 0
  rw [Modes.still_val,zero]
  simp only [Pi.zero_apply,add_zero]
  exact (hasDerivAt_const t (0:CVec)).hasDerivWithinAt

/-- Continuous preparation at a prescribed positive clock. -/
theorem Preparable.prepare_at {x : State} (hx : Preparable x) (hH : 0 < H) {ε : ℝ} (he : 0 < ε) :
    ∃ u g : ℝ → State,
      u 0 = Modes.still ∧ u H = x ∧ g 0 = Modes.still ∧ g H = Modes.still ∧
      ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H) ∧ Arc u (fun t => (g t).val) 0 H ∧
      (∫ t in 0..H, minusOne (g t).val) ≤ minusOne x.val + ε ∧
      (∫ t in 0..H, wiener (u t).val ^ 2) ≤ ε ∧
      ∀ k, x.val k = 0 → vectorField 1 x.val k = 0 → ∀ t ∈ Icc 0 H, (u t).val k = 0 := by
  obtain ⟨T,pos,short,u,g,start,finish,on,off,cg,arc,cost,action,hidden⟩ :=
    hx.prepare (lt_min he hH)
  let d := H-T
  have hd : 0 ≤ d := sub_nonneg.mpr (short.trans_le (min_le_right _ _)).le
  have le : d ≤ H := sub_le_self _ pos.le
  have eq : H-d = T := sub_sub_cancel _ _
  have gg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 (H-d)) := eq.symm ▸ cg
  refine ⟨wait d u,wait d g,waiting start hd,by rw [waited le,eq,finish],
    waiting on hd,by rw [waited le,eq,off],wait_cont on hd le gg,?_,?_,?_,?_⟩
  · exact attach (g := fun _ => Modes.still) (rest_arc d) (by rwa [eq]) start.symm hd le
  · have c := (path_masses (Primitive.continuous3 gg) (fun t _ => (g t).property.1.1)
      (fun _ _ _ => rfl)).1
    rw [wait_integral (fun y => minusOne y.val) (by simp [Modes.still_val,minusOne,negativeRow])
      on hd le c,eq]
    exact cost.trans (add_le_add le_rfl (min_le_left _ _))
  · have c := (path_masses arc.regular (fun t _ => (u t).property.1.1) (fun _ _ _ => rfl)).2.1
    rw [wait_integral (fun y => wiener y.val ^ 2) (by simp [Modes.still_val,wiener])
      start hd le (by rw [eq]; exact c.pow 2),eq]
    exact action.trans (min_le_left _ _)
  intro k empty flat t ht
  rcases le_total t d with early|late
  · rw [waiting start early,Modes.still_val]; rfl
  rw [waited late]
  exact hidden k empty flat _ ⟨sub_nonneg.mpr late,(sub_le_sub_right ht.2 d).trans_eq eq⟩

/-- Continuous preparation at a prescribed positive clock. -/
theorem prepare_at {x : State} (hx : FiniteField x) (hH : 0 < H) {ε : ℝ} (he : 0 < ε) :
    ∃ u g : ℝ → State,
      u 0 = Modes.still ∧ u H = x ∧ g 0 = Modes.still ∧ g H = Modes.still ∧
      ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H) ∧ Arc u (fun t => (g t).val) 0 H ∧
      (∫ t in 0..H, minusOne (g t).val) ≤ minusOne x.val + ε ∧
      (∫ t in 0..H, wiener (u t).val ^ 2) ≤ ε ∧
      ∀ k, x.val k = 0 → vectorField 1 x.val k = 0 → ∀ t ∈ Icc 0 H, (u t).val k = 0 := by
  exact hx.preparable.prepare_at hH he

end
end APulso.Slice
