import APulso.NextReading

/-! Three distinct launch tables on a line force every four-row
minor of their common direction to vanish. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section
variable {m : ℕ}

def BelowFour (g : Table m) : Prop :=
  ∀ (r : Fin 4 → Fin (m+1)) (c : Fin 4 → Fin (2*m+1)),
    (Matrix.of fun i j => g (r i) (c j)).det = 0

theorem belowFour_gram (u : LaunchData m) : BelowFour (gram u) := by
  intro r c
  let X : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i =>
    ![(u (front (r i))).re, (u (front (r i))).im]
  let Y : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j =>
    ![(u (c j)).re, (u (c j)).im] i
  have eq : (Matrix.of fun i j => gram u (r i) (c j)) = X * Y := by
    ext i j
    simp [gram,bracket,Complex.mul_re,X,Y,Matrix.mul_apply,Fin.sum_univ_two]
  rw [eq]
  by_contra ne
  have le := (Matrix.rank_mul_le_left X Y).trans X.rank_le_width
  rw [Matrix.rank_of_det_ne_zero ne,Fintype.card_fin] at le
  omega

/-- The difference factors through the two real coordinates of each
endpoint. At any third point on the line, both pairs of coordinates
are multiplied by nonzero scalars. -/
theorem belowFour_of_line {u v w : LaunchData m} {t : ℝ} (ht : t ≠ 0) (ht' : t ≠ 1)
    (line : gram u - gram w = t • (gram v - gram w)) : BelowFour (gram v - gram w) := by
  intro r c
  let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i =>
    ![(v (front (r i))).re, (v (front (r i))).im, -(w (front (r i))).re, -(w (front (r i))).im]
  let Y : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    ![(v (c j)).re, (v (c j)).im, (w (c j)).re, (w (c j)).im] i
  let D := Matrix.diagonal ![t,t,t-1,t-1]
  have diff : (Matrix.of fun i j => (gram v - gram w) (r i) (c j)) = X * Y := by
    ext i j
    simp [gram,bracket,Complex.mul_re,X,Y,Matrix.mul_apply,Fin.sum_univ_four]
    ring
  have third : (Matrix.of fun i j => gram u (r i) (c j)) = X * D * Y := by
    ext i j
    have entry := congrFun (congrFun line (r i)) (c j)
    rw [Matrix.mul_apply]
    simp [gram,bracket,Complex.mul_re,X,Y,D,Fin.sum_univ_four] at entry ⊢
    linarith only [entry]
  have invertible : D.det ≠ 0 := by
    simp [D,Matrix.det_diagonal,Fin.prod_univ_four,ht,sub_ne_zero.mpr ht']
  have zero := belowFour_gram u r c
  rw [third,Matrix.det_mul,Matrix.det_mul,mul_right_comm] at zero
  rw [diff,Matrix.det_mul]
  exact (mul_eq_zero.mp zero).resolve_right invertible

end
end APulso.Interference.Cosine.Profile.Products
