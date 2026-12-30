import APulso.UnitDifference

/-! A table can be approached by comparisons of a unit centre with an
empty one and still admit no pair of launches. Work at a fixed width. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows Set Filter Topology
noncomputable section

variable {m : ℕ}

/-- Divide an actual difference by its signed centre gap to compare a
unit centre with an empty one. -/
theorem normalized_difference {g : Table m} (ne : g 0 0 ≠ 0)
    {u v : LaunchData m} (eq : gram u - gram v = g) :
    UnitDifference ((g 0 0)⁻¹ • g) := by
  have gap : ‖atCol m 0 u‖^2 - ‖atCol m 0 v‖^2 = g 0 0 := by
    change ‖u 0‖^2 - ‖v 0‖^2 = g 0 0
    rw [← eq]
    simp [gram,show front (m := m) 0 = 0 from rfl,bracket,Complex.mul_re,
      Complex.sq_norm,Complex.normSq_apply]
  obtain ⟨U,V,hU,hV,e⟩ := normalize (atCol m 0) (u := u) (v := v)
    (sub_ne_zero.mp (gap.trans_ne ne))
  rw [gap,eq] at e
  exact (unit_iff _).mpr ⟨U,V,hU,hV,e⟩

/-- Two null orthogonal rows of the three signed products in §1.19.23
must be dependent, including in the columns outside the first block. -/
theorem UnitDifference.null_rows {g : Table m} (h : UnitDifference g)
    (i k : Fin (m+1)) (hi : rest g i (front i) = 0)
    (hk : rest g k (front k) = 0) (hik : rest g i (front k) = 0)
    (a b : Fin (2*m+1)) :
    rest g i a * rest g k b = rest g i b * rest g k a := by
  obtain ⟨_,x,y,z,_,_,_,prod⟩ := h
  rw [prod] at hi hk hik
  by_cases hz : x (front i) = 0
  · rw [hz] at hi
    have yz : y (front i)^2 + z (front i)^2 = 0 := by linear_combination -hi
    obtain ⟨hy,hz'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp yz
    simp [prod,hz,sq_eq_zero_iff.mp hy,sq_eq_zero_iff.mp hz']
  have minors :
      (x (front i) * y (front k) - x (front k) * y (front i))^2 +
      (x (front i) * z (front k) - x (front k) * z (front i))^2 = 0 := by
    linear_combination -(x (front k))^2 * hi - (x (front i))^2 * hk +
      2 * x (front i) * x (front k) * hik
  obtain ⟨hy,hz'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp minors
  have rel (j : Fin (2*m+1)) :
      x (front i) * rest g k j = x (front k) * rest g i j := by
    rw [prod,prod]
    linear_combination -y j * (sq_eq_zero_iff.mp hy) - z j * (sq_eq_zero_iff.mp hz')
  apply mul_left_cancel₀ hz
  linear_combination rest g i a * rel b - rest g i b * rel a

/-- The two negative diagonal entries shrink to zero while the last
two columns stay fixed. The three rows are the centre and two sums. -/
def approaching (s : ℝ) : Table 2 :=
  ![![1,0,0,0,0], ![0,-s^2,0,1,0], ![0,0,-s^2,0,1]]

theorem approaching_unit {s : ℝ} (hs : s ≠ 0) : UnitDifference (approaching s) := by
  apply (unit_iff _).mpr
  refine ⟨![1,0,0,0,0], ![0,⟨s,0⟩,⟨0,s⟩,⟨-s⁻¹,0⟩,⟨0,-s⁻¹⟩],rfl,rfl,?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [approaching,gram,bracket,front,Complex.mul_re,hs,sq]

theorem approaching_limit : Tendsto approaching (𝓝[>] 0) (𝓝 (approaching 0)) := by
  have c : Continuous approaching := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [approaching] <;> fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds (c.tendsto 0)

theorem limit_unattainable (u v : LaunchData 2) : gram u - gram v ≠ approaching 0 := by
  intro eq
  have h := normalized_difference (by simp [approaching]) eq
  rw [show approaching 0 0 0 = 1 from rfl,inv_one,one_smul] at h
  have e := h.null_rows 1 2 (by simp [rest,approaching,front])
    (by simp [rest,approaching,front]) (by simp [rest,approaching,front]) 3 4
  simp [rest,approaching,front] at e

private theorem approaching_lower (s : ℝ) : 1 ≤ ‖approaching s‖ := by
  have h := (norm_le_pi_norm (approaching s 0) 0).trans (norm_le_pi_norm (approaching s) 0)
  simpa [show approaching s 0 0 = 1 from rfl] using h

theorem limit_direction : approaching 0 ∈ unitDirections 2 := by
  have hn : ‖approaching 0‖ = 1 := by
    refine le_antisymm ?_ (approaching_lower 0)
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [approaching]
  have c := (approaching_limit.norm.inv₀ (by rw [hn]; exact one_ne_zero)).smul approaching_limit
  rw [hn,inv_one,one_smul] at c
  apply mem_closure_of_tendsto c
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ⟨approaching s,approaching_unit (show (0 : ℝ) < s from hs).ne',rfl⟩

/-- An auxiliary linear observation with kernel spanned by the limiting
table. The derivative observations of §1.19 use a different map. -/
def omitLimit : Table 2 →ₗ[ℝ] Table 2 where
  toFun g := g - g 0 0 • approaching 0
  map_add' g h := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' t g := by simp [smul_sub,smul_smul]

theorem omitLimit_exact (u v : LaunchData 2)
    (h : omitLimit (gram u) = omitLimit (gram v)) : gram u = gram v := by
  let g := gram u - gram v
  have hg : omitLimit g = 0 := by
    dsimp only [g]
    rw [map_sub,h,sub_self]
  change g - g 0 0 • approaching 0 = 0 at hg
  have eq := sub_eq_zero.mp hg
  by_cases z : g 0 0 = 0
  · rw [z,zero_smul] at eq
    exact sub_eq_zero.mp eq
  have unit := normalized_difference z (u := u) (v := v) rfl
  have same : (g 0 0)⁻¹ • g = approaching 0 := by
    calc
      _ = (g 0 0)⁻¹ • (g 0 0 • approaching 0) := congrArg ((g 0 0)⁻¹ • ·) eq
      _ = _ := inv_smul_smul₀ z _
  rw [same] at unit
  obtain ⟨a,b,_,_,bad⟩ := (unit_iff _).mp unit
  exact (limit_unattainable a b bad).elim

/-- The readings can be arbitrarily close with a fixed gap at the centre.
This rules out any uniform positive lower bound on actual differences. -/
theorem omitLimit_unstable {d : ℝ} (hd : 0 < d) :
    ∃ u v : LaunchData 2, u 0 = 1 ∧ v 0 = 0 ∧
      ‖omitLimit (gram u) - omitLimit (gram v)‖ < d ∧ 1 ≤ ‖gram u - gram v‖ := by
  have c := (omitLimit.continuous_of_finiteDimensional.tendsto _).comp approaching_limit
  have van : omitLimit (approaching 0) = 0 := by
    change approaching 0 - (approaching 0 0 0) • approaching 0 = 0
    rw [show approaching 0 0 0 = 1 from rfl,one_smul,sub_self]
  rw [van] at c
  have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ ‖omitLimit (approaching s)‖ < d := by
    filter_upwards [self_mem_nhdsWithin,c.norm.eventually (gt_mem_nhds (by simpa using hd))]
      with s hs h
    exact ⟨hs,h⟩
  obtain ⟨s,hs,bound⟩ := small.exists
  obtain ⟨u,v,one,zero,eq⟩ := (unit_iff _).mp (approaching_unit (show (0 : ℝ) < s from hs).ne')
  refine ⟨u,v,one,zero,?_⟩
  rw [← map_sub,eq]
  exact ⟨bound,approaching_lower s⟩

end
end APulso.Interference.Cosine.Profile.Products
