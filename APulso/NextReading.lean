import APulso.UnitDifference

/-! The two experiments in a pair agree through order N-1. If the
next reading decides whether the centre is empty, the sign of the
next difference cannot reverse along a continuous family of such pairs. -/

namespace APulso.Interference.Cosine.Profile.Products
open Set
noncomputable section
variable {m N : ℕ}

theorem extend_record (g : Table m) :
    measure m (N+1) g = 0 ↔ measure m N g = 0 ∧ test m N 0 0 g = 0 := by
  constructor
  · intro h
    exact ⟨funext fun n => congrFun h n.castSucc,congrFun h (Fin.last N)⟩
  rintro ⟨h,k⟩
  funext i
  by_cases lt : i.val < N
  · exact congrFun h ⟨i.val,lt⟩
  change test m i.val 0 0 g = 0
  rwa [show i.val = N by omega]

theorem next_norm {g : Table m} (prefix_zero : measure m N g = 0) :
    ‖measure m (N+1) g‖ = |test m N 0 0 g| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    by_cases lt : i.val < N
    · have e : measure m (N+1) g i = 0 := congrFun prefix_zero ⟨i.val,lt⟩
      rw [e,norm_zero]
      exact abs_nonneg _
    change ‖test m i.val 0 0 g‖ ≤ _
    rw [show i.val = N by omega,Real.norm_eq_abs]
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (measure m (N+1) g) (Fin.last N)

def DecidesCentre (m N : ℕ) : Prop :=
  ∀ u v : LaunchData m, readings N u = readings N v → v 0 = 0 → u 0 = 0

theorem decides_next_iff : DecidesCentre m (N+1) ↔
    ∀ g : Table m, UnitDifference g → measure m N g = 0 → test m N 0 0 g ≠ 0 := by
  change (∀ u v : LaunchData m, readings (N+1) u = readings (N+1) v →
    atCol m 0 v = 0 → atCol m 0 u = 0) ↔ _
  rw [zero_iff_square]
  constructor
  · intro decide g hg same h
    obtain ⟨u,v,agree,ne⟩ := centre_ambiguity_iff.mpr ⟨g,hg,(extend_record g).mpr ⟨same,h⟩⟩
    exact ne (decide u v agree)
  intro nonzero u v agree
  by_contra ne
  obtain ⟨g,hg,e⟩ := centre_ambiguity_iff.mp ⟨u,v,agree,ne⟩
  obtain ⟨same,h⟩ := (extend_record g).mp e
  exact nonzero g hg same h

theorem no_crossing (decide : DecidesCentre m (N+1)) (g : ℝ → Table m)
    (cont : ContinuousOn g (Icc 0 1))
    (family : ∀ t ∈ Icc (0:ℝ) 1, UnitDifference (g t) ∧ measure m N (g t) = 0)
    (start : test m N 0 0 (g 0) < 0) (finish : 0 < test m N 0 0 (g 1)) : False := by
  have c : ContinuousOn (fun t => test m N 0 0 (g t)) (Icc 0 1) :=
    (test m N 0 0).continuous_of_finiteDimensional.comp_continuousOn cont
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc zero_le_one c
    (show 0 ∈ Icc _ _ from ⟨start.le,finish.le⟩)
  exact decides_next_iff.mp decide _ (family t ht).1 (family t ht).2 zero

theorem last_gap {d : ℝ}
    (bound : ∀ u v : LaunchData m,
      d * ‖gram u - gram v‖ ≤ ‖readings (N+1) u - readings (N+1) v‖)
    {g : Table m} (unit : UnitDifference g) (same : measure m N g = 0) :
    d * ‖g‖ ≤ |test m N 0 0 g| := by
  rw [← next_norm same]
  exact (unit_test_iff d).mpr bound g unit

theorem stable_next_iff :
    (∃ d : ℝ, 0 < d ∧ ∀ u v : LaunchData m,
      d * ‖gram u - gram v‖ ≤ ‖readings (N+1) u - readings (N+1) v‖) ↔
    ∀ k ∈ unitDirections m, measure m N k = 0 → test m N 0 0 k ≠ 0 := by
  rw [← directions_iff]
  simp only [Ne,extend_record,not_and]

end
end APulso.Interference.Cosine.Profile.Products
