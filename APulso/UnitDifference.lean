import APulso.AbsentProduct

/-! The first row of a unit-against-empty comparison determines an
entire real component. Only three signed products remain to be supplied. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section

variable {m N : ℕ}

def rest (g : Table m) : Table m :=
  fun i j => g i j - g 0 (front i) * g 0 j

def UnitDifference (g : Table m) : Prop :=
  g 0 0 = 1 ∧ ∃ x y z : Fin (2*m+1) → ℝ, x 0 = 0 ∧ y 0 = 0 ∧ z 0 = 0 ∧
    ∀ i j, rest g i j = x (front i) * x j - y (front i) * y j - z (front i) * z j

theorem unit_first_row {u v : LaunchData m} (one : u 0 = 1) (zero : v 0 = 0)
    (j : Fin (2*m+1)) : (gram u - gram v) 0 j = (u j).re := by
  have f : front (m := m) 0 = 0 := rfl
  simp [gram,f,bracket,one,zero]

theorem unit_iff (g : Table m) : UnitDifference g ↔
    ∃ u v : LaunchData m, u 0 = 1 ∧ v 0 = 0 ∧ gram u - gram v = g := by
  constructor
  · rintro ⟨diag,x,y,z,hx,hy,hz,entry⟩
    refine ⟨fun j => ⟨g 0 j,x j⟩,fun j => ⟨y j,z j⟩,?_,?_,?_⟩
    · exact Complex.ext diag hx
    · exact Complex.ext hy hz
    funext i j
    have e := entry i j
    unfold rest at e
    simp [gram,bracket,Complex.mul_re]
    linarith only [e]
  rintro ⟨u,v,one,zero,rfl⟩
  refine ⟨by rw [unit_first_row one zero,one,Complex.one_re],
    fun j => (u j).im,fun j => (v j).re,fun j => (v j).im,
    by simp [one],by simp [zero],by simp [zero],?_⟩
  intro i j
  rw [rest,unit_first_row one zero,unit_first_row one zero]
  simp [gram,bracket,Complex.mul_re]
  ring

theorem unit_small {g : Table m} (h : UnitDifference g)
    (r : Fin 4 → Fin (m+1)) (c : Fin 4 → Fin (2*m+1)) :
    (Matrix.of fun a b => rest g (r a) (c b)).det = 0 := by
  obtain ⟨_,x,y,z,_,_,_,entry⟩ := h
  let A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun a =>
    ![x (front (r a)),-y (front (r a)),-z (front (r a))]
  let B : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i b =>
    ![x (c b),y (c b),z (c b)] i
  have eq : (Matrix.of fun a b => rest g (r a) (c b)) = A * B := by
    ext a b
    simp [entry,A,B,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  rw [eq]
  by_contra ne
  have le := (Matrix.rank_mul_le_left A B).trans A.rank_le_width
  rw [Matrix.rank_of_det_ne_zero ne,Fintype.card_fin] at le
  omega

theorem centre_ambiguity_iff :
    (∃ u v : LaunchData m, readings N u = readings N v ∧ ‖u 0‖^2 ≠ ‖v 0‖^2) ↔
    ∃ g : Table m, UnitDifference g ∧ measure m N g = 0 := by
  constructor
  · rintro ⟨u,v,same,ne⟩
    obtain ⟨U,V,one,zero,agree⟩ := unit_witness (atCol m 0) same ne
    refine ⟨_,(unit_iff _).mpr ⟨U,V,one,zero,rfl⟩,?_⟩
    rw [map_sub,sub_eq_zero]
    exact agree
  rintro ⟨g,h,zero⟩
  obtain ⟨u,v,hu,hv,rfl⟩ := (unit_iff g).mp h
  rw [map_sub,sub_eq_zero] at zero
  exact ⟨u,v,zero,by simp [hu,hv]⟩

theorem unit_test_iff (d : ℝ) :
    (∀ g : Table m, UnitDifference g → d * ‖g‖ ≤ ‖measure m N g‖) ↔
    (∀ u v : LaunchData m, d * ‖gram u - gram v‖ ≤ ‖readings N u - readings N v‖) := by
  rw [← unit_bound_iff (atCol m 0) ⟨fun _ => 1,rfl⟩]
  constructor
  · intro bound u v h k
    simpa only [readings,map_sub] using bound _ ((unit_iff _).mpr ⟨u,v,h,k,rfl⟩)
  intro bound g h
  obtain ⟨u,v,one,zero,rfl⟩ := (unit_iff g).mp h
  rw [map_sub]
  exact bound u v one zero

open Set

/-- Include limits of directions even when the original launches do
not stay bounded. This set is independent of the observation count. -/
def unitDirections (m : ℕ) : Set (Table m) :=
  closure {k | ∃ g : Table m, UnitDifference g ∧ k = ‖g‖⁻¹ • g}

theorem UnitDifference.ne {g : Table m} (h : UnitDifference g) : g ≠ 0 := by
  intro z
  have e := h.1
  simp [z] at e

theorem direction_sphere : unitDirections m ⊆ Metric.sphere (0 : Table m) 1 := by
  apply closure_minimal _ Metric.isClosed_sphere
  rintro k ⟨g,h,rfl⟩
  have pos := norm_pos_iff.mpr h.ne
  simp [norm_smul,pos.ne']

theorem compact_directions : IsCompact (unitDirections m) :=
  (isCompact_sphere _ _).of_isClosed_subset isClosed_closure direction_sphere

/-- An exact compact test for stability on differences of actual launches. -/
theorem directions_iff :
    (∀ k ∈ unitDirections m, measure m N k ≠ 0) ↔
    ∃ d : ℝ, 0 < d ∧ ∀ u v : LaunchData m,
      d * ‖gram u - gram v‖ ≤ ‖readings N u - readings N v‖ := by
  have cn := (measure m N).continuous_of_finiteDimensional.norm
  constructor
  · intro test
    obtain ⟨d,hd,bound⟩ := compact_directions.exists_forall_le' cn.continuousOn
      (fun k hk => norm_pos_iff.mpr (test k hk))
    refine ⟨d,hd,(unit_test_iff d).mp ?_⟩
    intro g h
    have pos := norm_pos_iff.mpr h.ne
    have e := bound _ (subset_closure ⟨g,h,rfl⟩)
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div] at e
    exact (le_div_iff₀ pos).mp e
  rintro ⟨d,hd,estimate⟩
  have cover : unitDirections m ⊆ {k | d ≤ ‖measure m N k‖} := by
    apply closure_minimal _ (isClosed_le continuous_const cn)
    rintro k ⟨g,h,rfl⟩
    have pos := norm_pos_iff.mpr h.ne
    rw [mem_ofPred_eq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div]
    exact (le_div_iff₀ pos).mpr ((unit_test_iff d).mpr estimate g h)
  intro k hk
  exact norm_pos_iff.mp (lt_of_lt_of_le hd (cover hk))

end
end APulso.Interference.Cosine.Profile.Products
