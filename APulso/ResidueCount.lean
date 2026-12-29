import APulso.SquareWeights

/-! Two weighted consequences of a quadratic count. The finite set may
contain equal radii. In each induction we keep the boundary term. -/

namespace APulso.ResidueCount
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {F : Finset ι} {a : ι → ℝ} {C R : ℝ}

def Sparse (F : Finset ι) (a : ι → ℝ) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ P : Finset ι, P ⊆ F → (∀ i ∈ P, a i ≤ r) → (P.card : ℝ) ≤ C * r^2

theorem Sparse.mono (h : Sparse F a C) {G : Finset ι} (sub : G ⊆ F) :
    Sparse G a C := fun r hr P hp => h r hr P (hp.trans sub)

private theorem lower (h : Sparse F a C) (hc : 0 ≤ C) (hr : 0 < R)
    (hp : ∀ i ∈ F, 0 < a i) (cut : ∀ i ∈ F, a i ≤ R) :
    (∑ i ∈ F, (a i)⁻¹) ≤ C*R + F.card/R := by
  induction F using Finset.strongInductionOn generalizing R with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · simpa using mul_nonneg hc hr.le
    obtain ⟨i,hi,top⟩ := exists_max_image F a ne
    have pos := hp i hi
    have le := cut i hi
    have cnt := h _ pos.le F Subset.rfl top
    have step := ih (F.erase i) (erase_ssubset hi) (h.mono (erase_subset ..)) pos
      (fun j hj => hp j (mem_of_mem_erase hj)) (fun j hj => top j (mem_of_mem_erase hj))
    have card : ((F.erase i).card : ℝ) + 1 = F.card := by
      exact_mod_cast card_erase_add_one hi
    rw [← sum_erase_add _ _ hi]
    refine (add_le_add_left step _).trans ?_
    rw [add_assoc (C * a i), ← one_div (a i), ← add_div, card]
    have nn := mul_nonneg (sub_nonneg.mpr le)
      (sub_nonneg.mpr (cnt.trans (show C*a i^2 ≤ C*a i*R by
        rw [sq, ← mul_assoc]; gcongr)))
    field_simp
    nlinarith only [nn]

theorem low (h : Sparse F a C) (hc : 0 ≤ C) (hr : 0 < R) (hp : ∀ i ∈ F, 0 < a i)
    (cut : ∀ i ∈ F, a i ≤ R) : (∑ i ∈ F, (a i)⁻¹) ≤ 2*C*R := by
  refine (lower h hc hr hp cut).trans ?_
  have b := (div_le_iff₀ hr).mpr ((h R hr.le F Subset.rfl cut).trans_eq
    (show C*R^2 = C*R*R by ring))
  linarith only [b]

private theorem change {m K : ℝ} (hc : 0 ≤ C) (hr : 0 < R) (le : R ≤ m)
    (cnt : K ≤ C*R^2) : 3*C/m - K/m^3 ≤ 3*C/R - K/R^3 := by
  have hm := hr.trans_le le
  have s : 0 ≤ 3*C*R^2*m^2 - K*(m^2 + R*m + R^2) := by
    refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_right cnt (by positivity)).trans ?_)
    rw [show 3*C*R^2*m^2 = C*R^2*(m^2 + m*m + m^2) by ring]
    gcongr
  have nn := mul_nonneg (sub_nonneg.mpr le) s
  field_simp
  nlinarith only [nn]

private theorem upper {K : ℝ} (hc : 0 ≤ C) (hr : 0 < R) (cut : ∀ i ∈ F, R ≤ a i)
    (count : ∀ r : ℝ, R ≤ r → ∀ P : Finset ι, P ⊆ F → (∀ i ∈ P, a i ≤ r) →
      (P.card : ℝ) + K ≤ C * r^2) :
    (∑ i ∈ F, 1 / a i^3) ≤ 3*C/R - K/R^3 := by
  induction F using Finset.strongInductionOn generalizing R K with
  | _ F ih =>
    have cnt : K ≤ C*R^2 := by
      simpa using count R le_rfl ∅ (empty_subset _) (by simp)
    rcases F.eq_empty_or_nonempty with rfl|ne
    · rw [sum_empty, sub_nonneg]
      field_simp
      nlinarith only [cnt, mul_nonneg hc (sq_nonneg R)]
    obtain ⟨i,hi,bot⟩ := exists_min_image F a ne
    have le := cut i hi
    have pos := hr.trans_le le
    have step := ih (F.erase i) (erase_ssubset hi) (K := K+1) pos
      (fun j hj => bot j (mem_of_mem_erase hj)) (by
        intro r ar P sub small
        have nin : i ∉ P := fun h => notMem_erase i F (sub h)
        have ht := count r (le.trans ar) (insert i P)
          (insert_subset hi (sub.trans (erase_subset ..))) (by
            simpa only [forall_mem_insert] using And.intro ar small)
        rw [card_insert_of_notMem nin, Nat.cast_add, Nat.cast_one] at ht
        linarith only [ht])
    rw [← sum_erase_add _ _ hi]
    refine (add_le_add_left step _).trans ?_
    rw [add_div]
    linarith only [change hc hr le cnt]

theorem high (h : Sparse F a C) (hc : 0 ≤ C) (hr : 0 < R) (_hp : ∀ i ∈ F, 0 < a i)
    (cut : ∀ i ∈ F, R < a i) : (∑ i ∈ F, 1 / a i ^ 3) ≤ 3*C/R := by
  simpa using upper (K := 0) hc hr (fun i hi => (cut i hi).le)
    (fun r hR P sub small => by simpa using h r (hr.le.trans hR) P sub small)

end
end APulso.ResidueCount
