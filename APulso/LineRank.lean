import APulso.OneRecord
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A third launch on an affine line forces the entire direction to
pass the three-row minor test. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section
variable {m : ℕ}

def BelowThree (g : Table m) : Prop :=
  ∀ (r : Fin 3 → Fin (m+1)) (c : Fin 3 → Fin (2*m+1)),
    (Matrix.of fun i j => g (r i) (c j)).det = 0

private def component (u : LaunchData m) (r : Fin 3 → Fin (m+1)) :
    (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
  (∑ i, (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight (u (front (r i))).re).prod
    (∑ i, (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight (u (front (r i))).im)

private def quadratic (r : Fin 3 → Fin (m+1)) (z : Fin 3 → ℝ)
    (g : Table m) : ℝ :=
  ∑ j, (∑ i, z i * g (r i) (front (r j))) * z j

private theorem weighted (u : LaunchData m) (r : Fin 3 → Fin (m+1))
    (z : Fin 3 → ℝ) (j : Fin (2*m+1)) :
    ∑ i, z i * gram u (r i) j =
      (component u r z).1 * (u j).re + (component u r z).2 * (u j).im := by
  simp [component,gram,bracket,Complex.mul_re,Fin.sum_univ_three]
  ring

private theorem square (u : LaunchData m) (r : Fin 3 → Fin (m+1)) (z : Fin 3 → ℝ) :
    quadratic r z (gram u) = (component u r z).1 ^ 2 + (component u r z).2 ^ 2 := by
  unfold quadratic
  simp_rw [weighted]
  simp [component,Fin.sum_univ_three]
  ring

private theorem dependence (u : LaunchData m) (r : Fin 3 → Fin (m+1)) :
    ∃ z : Fin 3 → ℝ, z ≠ 0 ∧ quadratic r z (gram u) = 0 := by
  have h : ¬Function.Injective (component u r) := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp [Module.finrank_prod] at le
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨z,hz,ne⟩ := h
  exact ⟨z,ne,by simp [square,hz]⟩

private theorem quadratic_nonneg (u : LaunchData m) (r : Fin 3 → Fin (m+1)) (z : Fin 3 → ℝ) :
    0 ≤ quadratic r z (gram u) := by
  rw [square]
  positivity

private theorem null_row {u : LaunchData m} {r : Fin 3 → Fin (m+1)} {z : Fin 3 → ℝ}
    (zero : quadratic r z (gram u) = 0) (j : Fin (2*m+1)) :
    ∑ i, z i * gram u (r i) j = 0 := by
  rw [square] at zero
  rw [weighted,show (component u r z).1 = 0 by nlinarith [sq_nonneg (component u r z).2],
    show (component u r z).2 = 0 by nlinarith [sq_nonneg (component u r z).1]]
  ring

private theorem null_both {u v w : LaunchData m} {t : ℝ} (ht : t ≠ 0) (ht' : t ≠ 1)
    (line : gram u - gram w = t • (gram v - gram w)) (r : Fin 3 → Fin (m+1)) :
    ∃ z : Fin 3 → ℝ, z ≠ 0 ∧ quadratic r z (gram v) = 0 ∧ quadratic r z (gram w) = 0 := by
  have rel (z : Fin 3 → ℝ) : quadratic r z (gram u) - quadratic r z (gram w) =
      t * (quadratic r z (gram v) - quadratic r z (gram w)) := by
    have f (g k : Table m) : quadratic r z g - quadratic r z k = quadratic r z (g-k) := by
      simp [quadratic,mul_sub,sub_mul,Finset.sum_sub_distrib]
    rw [f,f,line]
    simp [quadratic,Finset.mul_sum,mul_left_comm,mul_comm]
  rcases lt_or_gt_of_ne ht with neg|pos
  · obtain ⟨z,ne,h⟩ := dependence w r
    have eq := rel z
    rw [h,sub_zero,sub_zero] at eq
    refine ⟨z,ne,le_antisymm ?_ (quadratic_nonneg _ _ _),h⟩
    by_contra! p
    exact (quadratic_nonneg u r z).not_gt (eq.trans_lt (mul_neg_of_neg_of_pos neg p))
  rcases lt_or_gt_of_ne ht' with mid|large
  · obtain ⟨z,ne,h⟩ := dependence u r
    have e := rel z
    have a := quadratic_nonneg v r z
    have b := quadratic_nonneg w r z
    refine ⟨z,ne,le_antisymm ?_ a,le_antisymm ?_ b⟩
    · by_contra! p
      nlinarith only [e,h,mul_pos pos p,mul_nonneg (sub_nonneg.mpr mid.le) b]
    by_contra! p
    nlinarith only [e,h,mul_nonneg pos.le a,mul_pos (sub_pos.mpr mid) p]
  obtain ⟨z,ne,h⟩ := dependence v r
  have eq := rel z
  rw [h,zero_sub,mul_neg] at eq
  refine ⟨z,ne,h,le_antisymm ?_ (quadratic_nonneg _ _ _)⟩
  by_contra! p
  nlinarith only [eq,quadratic_nonneg u r z,mul_pos (sub_pos.mpr large) p]

/-- On any three rows use a dependence of the middle launch. The same
dependence holds for both ends, including their right-hand columns. -/
theorem belowThree_of_line {u v w : LaunchData m} {t : ℝ} (ht : t ≠ 0) (ht' : t ≠ 1)
    (line : gram u - gram w = t • (gram v - gram w)) : BelowThree (gram v - gram w) := by
  intro r c
  obtain ⟨z,hz,a,b⟩ := null_both ht ht' line r
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨z,hz,?_⟩
  funext j
  simp only [Matrix.vecMul,dotProduct,Matrix.of_apply,Pi.sub_apply,mul_sub,
    Finset.sum_sub_distrib,null_row a,null_row b,sub_zero,Pi.zero_apply]

/-- The same rank bound holds for all linear combinations of the two ends. -/
theorem belowThree_affine {u v w : LaunchData m} {t : ℝ} (ht : t ≠ 0) (ht' : t ≠ 1)
    (line : gram u - gram w = t • (gram v - gram w)) (x y : ℝ) :
    BelowThree (x • gram v + y • gram w) := by
  intro r c
  obtain ⟨z,hz,a,b⟩ := null_both ht ht' line r
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨z,hz,?_⟩
  funext j
  simp only [Matrix.vecMul,dotProduct,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,mul_add,Finset.sum_add_distrib,mul_left_comm (z _) x,mul_left_comm (z _) y,
    ← Finset.mul_sum,null_row a,null_row b,mul_zero,add_zero,Pi.zero_apply]

end
end APulso.Interference.Cosine.Profile.Products
