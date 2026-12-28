import APulso.OneRecord

/-! Recovery of an unordered pair from its record and the direction
of its difference. The endpoints need not be the only tables on the record. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section
variable {m N : ℕ}

/-- Both row and column coordinates of `k` use the factors of `g`. -/
def InFourSpace (g k : Table m) : Prop :=
  ∃ (X : Matrix (Fin (m+1)) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin (2*m+1)) ℝ)
    (C : Matrix (Fin 4) (Fin 4) ℝ), Matrix.of g = X * Y ∧ Matrix.of k = X * C * Y

/-- Inside the four-dimensional supports of a missed rank-four table,
the only missed direction is its own. -/
def UniqueInFour (m N : ℕ) : Prop :=
  ∀ g k : Table m, Invisible N g → Invisible N k → ¬ BelowFour g → InFourSpace g k →
    ∃ t : ℝ, k = t • g

theorem pair_factors (u v : LaunchData m) :
    ∃ (X : Matrix (Fin (m+1)) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin (2*m+1)) ℝ)
      (D : Matrix (Fin 4) (Fin 4) ℝ),
      Matrix.of (gram u - gram v) = X * Y ∧ Matrix.of (gram u) = X * D * Y := by
  let X : Matrix (Fin (m+1)) (Fin 4) ℝ := Matrix.of fun i =>
    ![(u (front i)).re, (u (front i)).im, -(v (front i)).re, -(v (front i)).im]
  let Y : Matrix (Fin 4) (Fin (2*m+1)) ℝ := Matrix.of fun i j =>
    ![(u j).re, (u j).im, (v j).re, (v j).im] i
  refine ⟨X,Y,Matrix.diagonal ![1,1,0,0],?_,?_⟩
  · ext i j
    simp [gram,bracket,Complex.mul_re,X,Y,Matrix.mul_apply,Fin.sum_univ_four]
    ring
  ext i j
  simp [gram,bracket,Complex.mul_re,X,Y,Matrix.mul_apply,Fin.sum_univ_four]

/-- A nonsingular minor lets us change both bases of a four-column
factorization, even when the recorded direction is only given up to scale. -/
theorem transport_four {g : Table m} {t : ℝ} (full : ¬ BelowFour g) (ht : t ≠ 0)
    {X U : Matrix (Fin (m+1)) (Fin 4) ℝ} {Y V : Matrix (Fin 4) (Fin (2*m+1)) ℝ}
    (base : Matrix.of g = X * Y) (other : U * V = t • Matrix.of g)
    (C : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ D : Matrix (Fin 4) (Fin 4) ℝ, U * C * V = X * D * Y := by
  unfold BelowFour at full
  push Not at full
  obtain ⟨r,c,minor⟩ := full
  change ((Matrix.of g).submatrix r c).det ≠ 0 at minor
  let A := U.submatrix r id
  let B := V.submatrix id c
  have ne : A.det * B.det ≠ 0 := by
    rw [← Matrix.det_mul,show A * B = (U * V).submatrix r c from
      (Matrix.submatrix_mul U V r id c Function.bijective_id).symm,other]
    change (t • (Matrix.of g).submatrix r c).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht) minor
  have a : IsUnit A.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul ne)
  have b : IsUnit B.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul ne)
  rw [base] at other
  have left : U = X * ((t • Y.submatrix id c) * B⁻¹) := by
    have eq : U * B = X * (t • Y.submatrix id c) := by
      rw [Matrix.mul_smul]
      change U.submatrix id id * V.submatrix id c =
        t • (X.submatrix id id * Y.submatrix id c)
      rw [← Matrix.submatrix_mul U V id id c Function.bijective_id,
        ← Matrix.submatrix_mul X Y id id c Function.bijective_id,other]
      rfl
    rw [← Matrix.mul_assoc,← eq,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ b,Matrix.mul_one]
  have right : V = (A⁻¹ * (t • X.submatrix r id)) * Y := by
    have eq : A * V = (t • X.submatrix r id) * Y := by
      rw [Matrix.smul_mul]
      change U.submatrix r id * V.submatrix id id =
        t • (X.submatrix r id * Y.submatrix id id)
      rw [← Matrix.submatrix_mul U V r id id Function.bijective_id,
        ← Matrix.submatrix_mul X Y r id id Function.bijective_id,other]
      rfl
    rw [Matrix.mul_assoc,← eq,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ a,Matrix.one_mul]
  refine ⟨(t • Y.submatrix id c * B⁻¹) * C * (A⁻¹ * (t • X.submatrix r id)),?_⟩
  rw [left,right]
  simp only [Matrix.mul_assoc]

/-- Each endpoint uses only the row and column spaces of the difference.
For the second endpoint exchange the launches and negate the scale. -/
theorem endpoint_in_four {g : Table m} {t : ℝ} (full : ¬ BelowFour g) (ht : t ≠ 0)
    {X : Matrix (Fin (m+1)) (Fin 4) ℝ} {Y : Matrix (Fin 4) (Fin (2*m+1)) ℝ}
    (base : Matrix.of g = X * Y) {u v : LaunchData m} (dir : gram u - gram v = t • g) :
    ∃ D : Matrix (Fin 4) (Fin 4) ℝ, Matrix.of (gram u) = X * D * Y := by
  obtain ⟨U,V,C,diff,first⟩ := pair_factors u v
  have eq : U * V = t • Matrix.of g := by rw [← diff,dir]; rfl
  rw [first]
  exact transport_four full ht base eq C

theorem common_four {u v x y : LaunchData m} {t : ℝ}
    (full : ¬ BelowFour (gram u - gram v)) (ht : t ≠ 0)
    (dir : gram x - gram y = t • (gram u - gram v)) :
    InFourSpace (gram u - gram v) (gram x - gram u) := by
  obtain ⟨X,Y,A,diff,first⟩ := pair_factors u v
  obtain ⟨B,second⟩ := endpoint_in_four full ht diff dir
  refine ⟨X,Y,B-A,diff,?_⟩
  change Matrix.of (gram x) - Matrix.of (gram u) = _
  rw [first,second,Matrix.mul_sub,Matrix.sub_mul]

theorem placed_endpoint (unique : UniqueInFour m N) {u v x y : LaunchData m}
    (same : readings N u = readings N v) (shared : readings N x = readings N u)
    (full : ¬ BelowFour (gram u - gram v)) {t : ℝ} (ht : t ≠ 0)
    (dir : gram x - gram y = t • (gram u - gram v)) :
    gram x = gram u ∨ gram x = gram v := by
  obtain ⟨s,hs⟩ := unique _ _ (invisible_diff same) (invisible_diff shared) full
    (common_four full ht dir)
  have line : gram x - gram v = (s+1) • (gram u - gram v) := by
    rw [add_smul,one_smul,← hs,sub_add_sub_cancel]
  by_cases zero : s+1 = 0
  · rw [zero,zero_smul] at line
    exact Or.inr (sub_eq_zero.mp line)
  by_cases one : s+1 = 1
  · rw [one,one_smul] at line
    exact Or.inl (sub_left_inj.mp line)
  exact (full (belowFour_of_line zero one line)).elim

/-- On a single record, the projective direction of a nontrivial pair
identifies both launch tables up to exchange. -/
theorem pair_placement (rank : FullFour m N) (unique : UniqueInFour m N)
    {u v x y : LaunchData m} (same : readings N u = readings N v)
    (shared : readings N x = readings N u) (other : readings N y = readings N u)
    (distinct : gram u ≠ gram v) {t : ℝ} (ht : t ≠ 0)
    (dir : gram x - gram y = t • (gram u - gram v)) :
    (gram x = gram u ∧ gram y = gram v) ∨ (gram x = gram v ∧ gram y = gram u) := by
  have full : ¬ BelowFour (gram u - gram v) :=
    fun h => distinct (sub_eq_zero.mp (rank _ (invisible_diff same) h))
  have different : gram x ≠ gram y := by
    apply sub_ne_zero.mp
    rw [dir]
    exact smul_ne_zero ht (sub_ne_zero.mpr distinct)
  have xcases := placed_endpoint unique same shared full ht dir
  have ycases := placed_endpoint unique same other full (neg_ne_zero.mpr ht)
    (show gram y - gram x = (-t) • (gram u - gram v) by rw [neg_smul,← dir,neg_sub])
  rcases xcases with xu | xv
  · exact Or.inl ⟨xu,ycases.resolve_left (fun yu => different (xu.trans yu.symm))⟩
  exact Or.inr ⟨xv,ycases.resolve_right (fun yv => different (xv.trans yv.symm))⟩

end
end APulso.Interference.Cosine.Profile.Products
