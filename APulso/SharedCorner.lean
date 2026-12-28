import APulso.LaunchProducts
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Recover a participant common to two differences of launch tables.
The six rows are the real and imaginary parts of the three launches,
in pairs. Only the matrix of front entries needs to be invertible. -/

namespace APulso.Interference.Cosine.Profile.Products
open Matrix
noncomputable section

def cornerSelector (k : Fin 3) : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal fun i => if i.val / 2 = k.val then 1 else 0

def cornerTable {J : Type*} (k : Fin 3) (S : Matrix (Fin 6) (Fin 6) ℝ)
    (T : Matrix (Fin 6) J ℝ) : Matrix (Fin 6) J ℝ :=
  Sᵀ * cornerSelector k * T

def cornerRows {J : Type*} (u : Fin 3 → J → ℂ) : Matrix (Fin 6) J ℝ :=
  Matrix.of fun i j =>
    ![(u 0 j).re,(u 0 j).im,(u 1 j).re,(u 1 j).im,(u 2 j).re,(u 2 j).im] i

theorem cornerTable_gram (u : Fin 3 → Fin 11 → ℂ) (k : Fin 3) :
    cornerTable k (cornerRows fun l i => u l (front (m := 5) i)) (cornerRows u) =
      Matrix.of (gram (m := 5) (u k)) := by
  ext i j
  rw [cornerTable, Matrix.mul_apply]
  fin_cases k <;>
    simp [cornerSelector,cornerRows,Fin.sum_univ_succ,gram,ThreeRows.bracket,Complex.mul_re]

/-- With front differences d,e and full second difference E, the
shared table is −2 d (d+e)⁻¹ E. Its right columns come along too. -/
theorem shared_corner {J : Type*} (S : Matrix (Fin 6) (Fin 6) ℝ)
    (T : Matrix (Fin 6) J ℝ) (independent : S.det ≠ 0) :
    let d := cornerTable 0 S S - cornerTable 2 S S
    let e := cornerTable 1 S S - cornerTable 2 S S
    let E := cornerTable 1 S T - cornerTable 2 S T
    (d + e).det ≠ 0 ∧ (-2 : ℝ) • (d * (d + e)⁻¹ * E) = cornerTable 2 S T := by
  let X := cornerSelector 0 - cornerSelector 2
  let Y := cornerSelector 1 - cornerSelector 2
  let R : Matrix (Fin 6) (Fin 6) ℝ := diagonal ![1,1,1,1,-1/2,-1/2]
  have cancel : (X + Y) * R = 1 := by
    simp only [X,Y,R,cornerSelector,diagonal_sub,diagonal_add,diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  have keep : (-2 : ℝ) • (X * R * Y) = cornerSelector 2 := by
    simp only [X,Y,R,cornerSelector,diagonal_sub,diagonal_mul_diagonal,← diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> norm_num
  have hs : IsUnit S.det := isUnit_iff_ne_zero.mpr independent
  have ht : IsUnit Sᵀ.det := by rwa [det_transpose]
  have inverse : (Sᵀ * (X + Y) * S) * (S⁻¹ * R * Sᵀ⁻¹) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left S _ hs, ← Matrix.mul_assoc (X + Y), cancel,
      Matrix.one_mul, mul_nonsing_inv _ ht]
  simp only [cornerTable,← Matrix.sub_mul,← Matrix.mul_sub,← Matrix.add_mul,← Matrix.mul_add]
  exact ⟨det_ne_zero_of_right_inverse inverse, by
    rw [inv_eq_right_inv inverse]
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left S _ hs, nonsing_inv_mul_cancel_left Sᵀ _ ht,
      ← Matrix.mul_assoc X R, ← Matrix.mul_assoc (X * R) Y, ← Matrix.mul_smul,
      ← Matrix.smul_mul, keep]⟩

end
end APulso.Interference.Cosine.Profile.Products
