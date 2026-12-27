import APulso.ThreadProfile

/-! Reflection and continuity on one lifted period. The invisible records
below are arbitrary continuous data, with no evolution equation imposed. -/

namespace APulso.Thread
open Real Set

/-- Observed labels and their reflections are dense throughout the lift. -/
def Covers (S : Set ℝ) : Prop :=
  Icc (-π/2) (3*π/2) ⊆ closure (S ∪ (fun r : ℝ => π-r) '' S)

/-- Agreement propagates first by reflection and then by continuity. -/
theorem Covers.determine {S : Set ℝ} (cover : Covers S) {f g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (mf : ∀ r, f (π-r) = -f r) (mg : ∀ r, g (π-r) = -g r)
    (e : Set.EqOn f g S) : Set.EqOn f g (Icc (-π/2) (3*π/2)) := by
  intro x hx
  apply closure_minimal _ (isClosed_eq cf cg) (cover hx)
  rintro y (hy | ⟨r,hr,rfl⟩)
  · exact e hy
  · change f (π-r) = g (π-r)
    rw [mf,mg,e hr]

/-- The left half meets every reflection orbit. -/
theorem covers_half : Covers (Icc (-π/2) (π/2)) := by
  intro x hx
  apply subset_closure
  rcases le_total x (π/2) with h | h
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨π-x,⟨by linarith [hx.2],by linarith⟩,sub_sub_cancel _ _⟩

/-- The limiting labels can be omitted. -/
theorem covers_open_half : Covers (Ioo (-π/2) (π/2)) := by
  intro x hx
  have pos : -π/2 < π/2 := by linarith [pi_pos]
  rcases le_total x (π/2) with h | h
  · apply closure_mono (subset_union_left (t := (fun r : ℝ => π-r) '' Ioo (-π/2) (π/2)))
    rw [closure_Ioo pos.ne]
    exact ⟨hx.1,h⟩
  · apply closure_mono (show Ioo (π/2) (3*π/2) ⊆ _ from ?_)
    · rw [closure_Ioo (by linarith : π/2 ≠ 3*π/2)]
      exact ⟨h,hx.2⟩
    intro y hy
    exact Or.inr ⟨π-y,⟨by linarith [hy.2],by linarith [hy.1]⟩,sub_sub_cancel _ _⟩

/-- This half reflects into itself and misses an open interval. -/
theorem not_covers_middle : ¬ Covers (Icc 0 π) := by
  intro h
  have sub : Icc 0 π ∪ (fun r : ℝ => π-r) '' Icc 0 π ⊆ Icc 0 π := by
    rintro x (hx | ⟨r,hr,rfl⟩)
    · exact hx
    exact ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
  have a := closure_minimal sub isClosed_Icc
    (h (left_mem_Icc.mpr (by linarith [pi_pos])))
  linarith [a.1,pi_pos]

/-- A missed open interval supports a detectable antisymmetric discrepancy. -/
theorem invisible_of_not_covers {S : Set ℝ} (h : ¬ Covers S) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ r, f (π-r) = -f r) ∧
      EqOn f 0 S ∧ ¬ EqOn f 0 (Icc (-π/2) (3*π/2)) := by
  unfold Covers at h
  obtain ⟨r,hr,miss⟩ := Set.not_subset.mp h
  obtain ⟨r,hr,miss,ne⟩ : ∃ x ∈ Icc (-π/2) (3*π/2),
      x ∉ closure (S ∪ (fun r : ℝ => π-r) '' S) ∧ x ≠ π-x := by
    by_cases e : r = π-r
    · obtain ⟨δ,pos,ball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl r miss
      let d := min (δ/2) (π/2)
      have dp : 0 < d := lt_min (by linarith) (by positivity)
      refine ⟨r+d,⟨by linarith [hr.1],by linarith [min_le_right (δ/2) (π/2)]⟩,
        ball ?_,by linarith⟩
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos dp]
      linarith [min_le_left (δ/2) (π/2)]
    exact ⟨r,hr,miss,e⟩
  let F := closure (S ∪ (fun x : ℝ => π-x) '' S) ∪ {π-r}
  have closed : IsClosed F := isClosed_closure.union isClosed_singleton
  have outside : r ∈ Fᶜ := fun m => m.elim miss ne
  obtain ⟨δ,pos,ball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl r outside
  let g (x : ℝ) := max 0 (δ - dist x r)
  have cg : Continuous g := by unfold g; fun_prop
  have zero {x : ℝ} (hx : x ∈ F) : g x = 0 :=
    max_eq_left (sub_nonpos.mpr (le_of_not_gt fun e => ball (Metric.mem_ball.mpr e) hx))
  refine ⟨fun x => g x - g (π-x), cg.sub (cg.comp (continuous_const.sub continuous_id)),
    fun x => by simp, ?_, ?_⟩
  · intro x hx
    exact sub_eq_zero.mpr ((zero (Or.inl (subset_closure (Or.inl hx)))).trans
      (zero (Or.inl (subset_closure (Or.inr ⟨x,hx,rfl⟩)))).symm)
  · intro e
    have at_r : g r = δ := by simp [g,pos.le]
    have at_mirror : g (π-r) = 0 := zero (Or.inr rfl)
    have eq : g r - g (π-r) = 0 := e hr
    linarith

/-- The discrepancy can respect the identification of the two endpoints. -/
theorem invisible_with_endpoints {S : Set ℝ} (h : ¬ Covers S) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ r, f (π-r) = -f r) ∧
      EqOn f 0 (S ∪ {-π/2,3*π/2}) ∧ ¬ EqOn f 0 (Icc (-π/2) (3*π/2)) := by
  apply invisible_of_not_covers
  intro cover
  apply h
  unfold Covers
  rw [← closure_Ioo (by linarith [pi_pos] : -π/2 ≠ 3*π/2)]
  apply closure_minimal _ isClosed_closure
  intro x hx
  have sub : (S ∪ {-π/2,3*π/2}) ∪ (fun r : ℝ => π-r) '' (S ∪ {-π/2,3*π/2}) ⊆
      closure (S ∪ (fun r : ℝ => π-r) '' S) ∪ {-π/2,3*π/2} := by
    rintro y ((hy | hy) | ⟨z,hz | hz,rfl⟩)
    · exact Or.inl (subset_closure (Or.inl hy))
    · exact Or.inr hy
    · exact Or.inl (subset_closure (Or.inr ⟨z,hz,rfl⟩))
    · simp only [mem_insert_iff,mem_singleton_iff] at hz
      right
      simp only [mem_insert_iff,mem_singleton_iff]
      rcases hz with a | a
      · right; linarith
      · left; linarith
  rcases closure_minimal sub (isClosed_closure.union (Set.Finite.insert _ (Set.finite_singleton _)).isClosed)
      (cover (Ioo_subset_Icc_self hx)) with a | a
  · exact a
  simp only [mem_insert_iff,mem_singleton_iff] at a
  rcases a with a | a <;> linarith [hx.1,hx.2]

end APulso.Thread
