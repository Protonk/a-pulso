import APulso.NextReading

/-! Keep the record fixed. An extra measurement of the centre square
may resolve the ambiguity, even before observing the next derivative. -/

namespace APulso.Interference.Cosine.Profile.Products
noncomputable section
variable {m N : ℕ}

theorem gram_centre (u : LaunchData m) : gram u 0 0 = ‖u 0‖^2 := by
  change ThreeRows.bracket (u 0) (u 0) = _
  simp [ThreeRows.bracket,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]

theorem gram_difference (u v : LaunchData m) :
    Symmetric (gram u - gram v) ∧ Small (gram u - gram v) := by
  obtain ⟨p,_,rfl⟩ := realize u
  obtain ⟨q,_,rfl⟩ := realize v
  rw [gram_coords,gram_coords]
  refine ⟨?_,small_diff p q m⟩
  intro i j
  simp only [Pi.sub_apply,symmetric p m i j,symmetric q m i j]

def Invisible (N : ℕ) (g : Table m) : Prop :=
  Symmetric g ∧ Small g ∧ measure m N g = 0

theorem invisible_diff {u v : LaunchData m} (same : readings N u = readings N v) :
    Invisible N (gram u - gram v) := by
  exact ⟨(gram_difference u v).1,(gram_difference u v).2,by rw [map_sub,sub_eq_zero]; exact same⟩

def WithCentre (m N : ℕ) : Prop :=
  ∀ g : Table m, Invisible N g → g 0 0 = 0 → g = 0

theorem recover_with_centre (h : WithCentre m N) {u v : LaunchData m}
    (same : readings N u = readings N v) (size : ‖u 0‖^2 = ‖v 0‖^2) :
    gram u = gram v := by
  apply sub_eq_zero.mp
  apply h _ (invisible_diff same)
  simp only [Pi.sub_apply,gram_centre,size,sub_self]

theorem stable_extra (L : Table m →ₗ[ℝ] ℝ)
    (h : ∀ g, Invisible N g → L g = 0 → g = 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ u v : LaunchData m,
      d * ‖gram u - gram v‖ ≤ max ‖readings N u - readings N v‖ |L (gram u) - L (gram v)| := by
  let pair := (measure m N).prod L
  have sep : ∀ g, Symmetric g → Small g → pair g = 0 → g = 0 := by
    intro g sym small zero
    exact h g ⟨sym,small,congrArg Prod.fst zero⟩ (congrArg Prod.snd zero)
  obtain ⟨d,hd,bound⟩ := lower_for pair sep
  refine ⟨d,hd,?_⟩
  intro u v
  obtain ⟨sym,small⟩ := gram_difference u v
  have e := bound _ sym small
  rw [map_sub,Prod.norm_def] at e
  rwa [← Real.norm_eq_abs]

theorem stable_with_centre (h : WithCentre m N) :
    ∃ d : ℝ, 0 < d ∧ ∀ u v : LaunchData m,
      d * ‖gram u - gram v‖ ≤ max ‖readings N u - readings N v‖ |‖u 0‖^2 - ‖v 0‖^2| := by
  let L : Table m →ₗ[ℝ] ℝ := ⟨⟨fun g => g 0 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  obtain ⟨d,hd,bound⟩ := stable_extra (N := N) L h
  refine ⟨d,hd,fun u v => ?_⟩
  rw [← gram_centre,← gram_centre]
  exact bound u v

end
end APulso.Interference.Cosine.Profile.Products
