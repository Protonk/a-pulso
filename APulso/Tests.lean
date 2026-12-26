import APulso.ForcedValue

/-! A class of terminal questions closed under forced evolution and
kicks. All comparisons include the possibility of a missing endpoint. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure Set
noncomputable section

structure StableTest (φ : State → ℝ) : Prop where
  range : ∀ a, φ a ∈ Icc (0:ℝ) 1
  lip : ∀ a b : State, |φ a - φ b| ≤ 3 * minusOne (a.val - b.val)

variable {φ : State → ℝ} {g u : ℝ → State} {s t H : ℝ}

theorem stable_one : StableTest (fun _ => 1) :=
  ⟨fun _ => ⟨zero_le_one,le_rfl⟩, fun a b => by
    rw [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (minusOne_nonneg _)⟩

theorem stable_payoff (tail : List Instruction) : StableTest (payoff tail) :=
  ⟨payoff_mem tail,payoff_lipschitz tail⟩

theorem stable_observable : StableTest observable := by
  simpa only [show payoff [] = observable from funext (fun _ => by rw [payoff])]
    using stable_payoff []

theorem StableTest.kick (test : StableTest φ) (d : State) :
    StableTest (fun a => φ (addKick a d)) := by
  refine ⟨fun a => test.range _, fun a b => ?_⟩
  simpa only [addKick,add_sub_add_right_eq_sub] using test.lip (addKick a d) (addKick b d)

theorem StableTest.bound (test : StableTest φ) (g : ℝ → State) (st : s ≤ t) (a : State) :
    forcedValue g s t φ a ∈ Icc (0:ℝ) 1 := by
  by_cases live : ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s t
  · obtain ⟨u,init,hu⟩ := live
    rw [hu.value st init]
    have pos := (arcWeight_pos u s t).le
    exact ⟨mul_nonneg pos (test.range _).1,
      (mul_le_of_le_one_right pos (test.range _).2).trans (arcWeight_le_one _ st)⟩
  rw [forcedValue_of_failure _ live]
  exact ⟨le_rfl,zero_le_one⟩

private theorem StableTest.loss (test : StableTest φ) (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (a b : State) :
    forcedValue g s H φ a - forcedValue g s H φ b ≤ 3 * minusOne (b.val - a.val) := by
  have nn := (test.bound g hs.2 b).1
  by_cases live : ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s H
  · obtain ⟨u,init,hu⟩ := live
    subst a
    rw [hu.value hs.2 rfl]
    have pos := (arcWeight_pos u s H).le
    by_cases small : 3 * minusOne (b.val - (u s).val) < arcWeight u s H
    · obtain ⟨v,start,hv⟩ := hu.nearby cg hs b small
      subst b
      rw [hv.value hs.2 rfl]
      have cmp := hu.compare hv hs.2 small
      rw [abs_sub_comm] at cmp
      have err := terminal_product_bound (q := arcWeight v s H) pos
        (test.range _).1 (test.range _).2 (test.lip (v H) (u H))
      exact (abs_sub_le_iff.mp (err.trans cmp)).2
    · exact (sub_le_self _ nn).trans ((mul_le_of_le_one_right pos (test.range _).2).trans
        (le_of_not_gt small))
  rw [forcedValue_of_failure _ live]
  exact (sub_le_self _ nn).trans (mul_nonneg (by norm_num) (minusOne_nonneg _))

/-- There is no budget or attainment premise on either initial field. -/
theorem StableTest.force (test : StableTest φ) (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) :
    StableTest (forcedValue g s H φ) := by
  refine ⟨test.bound g hs.2, fun a b => abs_sub_le_iff.mpr ⟨?_,test.loss hs cg b a⟩⟩
  rw [minusOne_sub_rev]
  exact test.loss hs cg a b

/-- Transport the question back from H to τ, insert d, then transport
back to zero. -/
def editedValue (g : ℝ → State) (τ H : ℝ) (d : State) (φ : State → ℝ) :=
  forcedValue g 0 τ (fun x => forcedValue g τ H φ (addKick x d))

/-- A positive edited answer requires both forced pieces and a
positive result on the terminal test. -/
theorem editedValue_pos_iff (ht : t ∈ Icc 0 H) (a d : State) :
    0 < editedValue g t H d φ a ↔
      ∃ u v : ℝ → State, u 0 = a ∧ Arc u (fun x => (g x).val) 0 t ∧
        v t = addKick (u t) d ∧ Arc v (fun x => (g x).val) t H ∧ 0 < φ (v H) := by
  simp only [editedValue, forcedValue_test_pos_iff ht.1, forcedValue_test_pos_iff ht.2]
  constructor
  · rintro ⟨u,init,hu,v,jump,hv,pos⟩
    exact ⟨u,v,init,hu,jump,hv,pos⟩
  · rintro ⟨u,v,init,hu,jump,hv,pos⟩
    exact ⟨u,init,hu,v,jump,hv,pos⟩

theorem StableTest.edited (test : StableTest φ) (ht : t ∈ Icc 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (d : State) :
    StableTest (editedValue g t H d φ) :=
  ((test.force ht cg).kick d).force (left_mem_Icc.mpr ht.1) (cg.mono (Icc_subset_Icc_right ht.2))

/-- The price of an edit is discounted by the unchanged prefix, even
when one continuation fails. -/
theorem StableTest.edit_bound (test : StableTest φ) (ht : t ∈ Icc 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (a d : State) :
    |editedValue g t H d φ a - forcedValue g 0 H φ a| ≤
      forcedValue g 0 t (fun _ => 1) a * (3 * minusOne d.val) := by
  rw [editedValue, forcedValue_restart _ ht.1 ht.2]
  by_cases pre : ∃ u : ℝ → State, u 0 = a ∧ Arc u (fun x => (g x).val) 0 t
  · obtain ⟨u,init,hu⟩ := pre
    simp only [hu.value ht.1 init, mul_one, ← mul_sub, abs_mul, abs_of_pos (arcWeight_pos u 0 t)]
    apply mul_le_mul_of_nonneg_left _ (arcWeight_pos _ _ _).le
    simpa only [addKick,add_sub_cancel_left] using
      (test.force ht cg).lip (addKick (u t) d) (u t)
  simp only [forcedValue_of_failure _ pre, sub_self, abs_zero, zero_mul, le_refl]

end
end APulso
