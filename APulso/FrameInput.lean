import APulso.FrameSpatial

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.GlobalControl
open Toromi.Lifetime Toromi.PeriodicStability Set Filter
noncomputable section

variable {g : ℝ → State} {H : ℝ}

theorem encoded_continuous (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) :
    ContinuousOn (fun x => Primitive.encode (g x)) (Icc 0 H) :=
  continuousOn_iff_continuous_domRestrict.mpr ((continuousOn_iff_continuous_domRestrict.mp cg).subtype_mk (fun x => (Primitive.encode (g x)).property))

theorem moving_continuous (e : Point) (L : ℝ) {g : ℝ → State} {H : ℝ}
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) :
    ContinuousOn (fun x => hilbert5 (moving e L g x)) (Icc 0 H) := by
  simp only [moving, Primitive.decode_hilbert5]
  exact continuous_subtype_val.comp_continuousOn (continuousOn_drive e (encoded_continuous cg) L)

theorem mass_le (a : State) : wiener a.val ≤ plusOne a.val := by
  have sm := summable_masses a.property.1.1
    (lower_order a.property.1.1 (by decide : 3 ≤ 5) a.property.2)
  apply sm.2.1.tsum_le_tsum _ sm.2.2
  intro k
  rw [profile, pow_one]
  by_cases hk : k = 0
  · simp [hk,a.property.1.1]
  exact le_mul_of_one_le_left (norm_nonneg _) (frequency_gap hk)

theorem input_small (e : Point) (hne : ∀ k : Lattice, k ≠ 0 → rate e k ≠ 0)
    (hH : 0 ≤ H) (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ (t : ℝ) (ht : t ∈ Icc 0 H), ∀ x ∈ Icc 0 t,
      plusOne (Primitive.path (moving e L g) ht.1 x).val ≤ δ ∧
      wiener (Primitive.path (moving e L g) ht.1 x).val ≤ δ := by
  filter_upwards [impulse_small hH e hne (encoded_continuous cg) δ hd] with L small
  intro t ht x hx
  have hxH : x ∈ Icc 0 H := ⟨hx.1,hx.2.trans ht.2⟩
  have eq : Primitive.path (moving e L g) ht.1 x =
      Primitive.decode (impulse e (fun s => Primitive.encode (g s)) L x) := by
    apply Subtype.ext
    funext k
    have c := (continuousOn_drive e (encoded_continuous cg) L).mono (Icc_subset_Icc le_rfl hxH.2)
    rw [← sub_zero ((Primitive.path (moving e L g) ht.1 x).val k),
      ← show (Primitive.path (moving e L g) ht.1 0).val k = 0 from congrFun (Primitive.origin _ _) k,
      Primitive.increment ht.1 ((moving_continuous e L cg).mono (Icc_subset_Icc le_rfl ht.2))
        le_rfl hx.1 hx.2 k]
    unfold impulse
    change _ = Primitive.read k _
    rw [← (Primitive.read k).intervalIntegral_comp_comm (c.intervalIntegrable_of_Icc hx.1)]
    rfl
  rw [eq]
  exact ⟨(small x hxH).le, (mass_le _).trans (small x hxH).le⟩

end
end APulso.Frame
