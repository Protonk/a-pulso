import APulso.OneRecord

/-! A scalar observation that misses none of the remaining directions
completes the record. A ratio of two observations can identify a direction
without knowing the scale of the difference. -/

namespace APulso.Interference.Cosine.Profile.Products
noncomputable section
variable {m N : ℕ} {L M : Table m →ₗ[ℝ] ℝ}

/-- A failed extra reading has an actual unit-against-empty witness.
Normalization preserves both agreements, though it may change the record. -/
theorem bad_extra_iff (centre : WithCentre m N) (L : Table m →ₗ[ℝ] ℝ) :
    (∃ u v : LaunchData m, readings N u = readings N v ∧
      L (gram u) = L (gram v) ∧ gram u ≠ gram v) ↔
    ∃ g : Table m, UnitDifference g ∧ measure m N g = 0 ∧ L g = 0 := by
  constructor
  · rintro ⟨u,v,same,extra,ne⟩
    have size : ‖u 0‖^2 ≠ ‖v 0‖^2 := fun e => ne (recover_with_centre centre same e)
    obtain ⟨U,V,one,zero,diff⟩ := normalize (atCol m 0) size
    refine ⟨gram U - gram V,(unit_iff _).mpr ⟨U,V,one,zero,rfl⟩,?_,?_⟩
    · rw [diff,map_smul,(invisible_diff same).2.2,smul_zero]
    rw [diff,map_smul,map_sub,extra,sub_self,smul_zero]
  rintro ⟨g,unit,same,extra⟩
  obtain ⟨u,v,_,_,rfl⟩ := (unit_iff g).mp unit
  rw [map_sub,sub_eq_zero] at same extra
  exact ⟨u,v,same,extra,sub_ne_zero.mp unit.ne⟩

theorem unit_in_slice {g : Table m} (unit : UnitDifference g) (same : measure m N g = 0) :
    g ∈ Slice m N := by
  obtain ⟨u,v,_,_,rfl⟩ := (unit_iff g).mp unit
  exact ⟨⟨(gram_difference u v).1,(gram_difference u v).2,same⟩,unit.1⟩

/-- Distinct normalized directions give distinct hyperplanes of probes. -/
theorem same_probe_zeros {g k : Table m} (hg : g 0 0 = 1) (hk : k 0 0 = 1)
    (zeros : ∀ P : Table m →ₗ[ℝ] ℝ, P g = 0 → P k = 0) : g = k := by
  let entry (i j) : Table m →ₗ[ℝ] ℝ := ⟨⟨fun a => a i j,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  funext i j
  have eq := zeros (entry i j - g i j • entry 0 0)
    (show g i j - g i j * g 0 0 = 0 by rw [hg,mul_one,sub_self])
  change k i j - g i j * k 0 0 = 0 at eq
  rw [hk,mul_one,sub_eq_zero] at eq
  exact eq.symm

theorem extra_ne_zero (centre : WithCentre m N) (nonzero : ∀ x ∈ Slice m N, L x ≠ 0)
    {g : Table m} (hg : Invisible N g) (ng : g ≠ 0) : L g ≠ 0 := by
  have h := nonzero _ (in_slice hg (fun e => ng (centre _ hg e)))
  intro zero
  exact h (by rw [map_smul,zero,smul_zero])

theorem stable_of_slice (centre : WithCentre m N) (nonzero : ∀ x ∈ Slice m N, L x ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ u v : LaunchData m,
      d * ‖gram u - gram v‖ ≤ max ‖readings N u - readings N v‖ |L (gram u) - L (gram v)| := by
  apply stable_extra L
  intro g hg zero
  by_contra ng
  exact extra_ne_zero centre nonzero hg ng zero

/-- Only the denominator needs to avoid zero. -/
theorem same_direction_of_ratio (centre : WithCentre m N)
    (nonzero : ∀ x ∈ Slice m N, M x ≠ 0)
    (separate : Set.InjOn (fun x => L x / M x) (Slice m N))
    {g k : Table m} (hg : Invisible N g) (hk : Invisible N k) (ng : g ≠ 0) (nk : k ≠ 0)
    (same : L g / M g = L k / M k) :
    (g 0 0)⁻¹ • g = (k 0 0)⁻¹ • k := by
  have a := in_slice hg (fun e => ng (centre _ hg e))
  have b := in_slice hk (fun e => nk (centre _ hk e))
  apply separate a b
  rw [div_eq_div_iff (nonzero _ a) (nonzero _ b)]
  rw [div_eq_div_iff (extra_ne_zero centre nonzero hg ng)
    (extra_ne_zero centre nonzero hk nk)] at same
  simp only [map_smul,smul_eq_mul]
  linear_combination ((g 0 0)⁻¹ * (k 0 0)⁻¹) * same

/-- Keep the comparison fixed and vary the extra reading. Arbitrarily
close rational coefficients give opposite signs and arbitrarily weak
bounds on this same pair. -/
theorem bracket_reading (L : Table m →ₗ[ℝ] ℝ) {g : Table m} (unit : UnitDifference g)
    {d : ℝ} (pos : 0 < d) :
    ∃ a b : ℚ, a < b ∧
      0 < L g - (a : ℝ) * g 0 0 ∧ L g - (a : ℝ) * g 0 0 < d * ‖g‖ ∧
      -(d * ‖g‖) < L g - (b : ℝ) * g 0 0 ∧ L g - (b : ℝ) * g 0 0 < 0 := by
  have h := mul_pos pos (norm_pos_iff.mpr unit.ne)
  obtain ⟨a,lo,lt⟩ := exists_rat_btwn (sub_lt_self (L g) h)
  obtain ⟨b,gt,hi⟩ := exists_rat_btwn (lt_add_of_pos_right (L g) h)
  refine ⟨a,b,Rat.cast_lt.mp (lt.trans gt),?_⟩
  rw [unit.1,mul_one,mul_one]
  exact ⟨sub_pos.mpr lt,by linarith only [lo],by linarith only [hi],sub_neg.mpr gt⟩

end
end APulso.Interference.Cosine.Profile.Products
