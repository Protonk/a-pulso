import APulso.LineRank

/-! Every symmetric-front direction with vanishing three-row minors
can be traversed by launch tables. The common offset is chosen once. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section
variable {m : ℕ}

/-- Two rows generate the table. If one suffices, choose it twice. -/
theorem two_rows {g : Table m} (small : BelowThree g) :
    ∃ (k l : Fin (m+1)) (p q : Fin (m+1) → ℝ),
      ∀ i j, g i j = p i * g k j + q i * g l j := by
  by_cases h : ∃ k l u v, g k u * g l v - g k v * g l u ≠ 0
  · obtain ⟨k,l,u,v,nonzero⟩ := h
    let d := g k u * g l v - g k v * g l u
    refine ⟨k,l,fun i => (g i u * g l v - g i v * g l u) / d,
      fun i => (g k u * g i v - g k v * g i u) / d,?_⟩
    intro i j
    have det := small ![k,l,i] ![u,v,j]
    simp [Matrix.det_fin_three] at det
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff nonzero]
    linear_combination det
  push Not at h
  by_cases z : ∃ k u, g k u ≠ 0
  · obtain ⟨k,u,nonzero⟩ := z
    refine ⟨k,k,fun i => g i u / g k u,0,?_⟩
    intro i j
    rw [Pi.zero_apply,zero_mul,add_zero,div_mul_eq_mul_div,eq_div_iff nonzero]
    linear_combination h k i u j
  push Not at z
  exact ⟨0,0,0,0,fun i j => by simp [z]⟩

/-- Inverse triangular coordinates for a symmetric form with both
diagonal entries strictly larger than the absolute off-diagonal. -/
private theorem coordinates {a b c : ℝ} (ha : |b| < a) (hc : |b| < c) :
    ∃ f : ℝ → ℝ → ℂ, ∀ p q x y : ℝ,
      bracket (f (a*p+b*q) (b*p+c*q)) (f x y) = p*x + q*y := by
  have pos := lt_of_le_of_lt (abs_nonneg b) ha
  have pd : 0 < a*c - b^2 := by
    have h := mul_le_mul_of_nonneg_right ha.le (abs_nonneg b)
    nlinarith only [h,mul_lt_mul_of_pos_left hc pos,sq_abs b]
  let d := a*c - b^2
  have prod : 0 < a*d := mul_pos pos pd
  refine ⟨fun x y => ⟨x / Real.sqrt a,(a*y-b*x) / Real.sqrt (a*d)⟩,?_⟩
  intro p q x y
  simp only [bracket,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul,
    sub_neg_eq_add,div_mul_div_comm,← pow_two,Real.sq_sqrt pos.le,Real.sq_sqrt prod.le]
  rw [show a*(b*p+c*q)-b*(a*p+b*q)=d*q by unfold d; ring]
  have nz : d ≠ 0 := pd.ne'
  field_simp
  ring

private theorem dominates {t L a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (big : |a| + |b| < L) : |t*b| < L + t*a := by
  have shrink (x : ℝ) : |t*x| ≤ |x| := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_of_le_one_left (abs_nonneg x) ht'
  linarith only [big,shrink a,shrink b,neg_le_abs (t*a)]

/-- The entire segment consists of realizable tables. It need not
start at zero, even when the direction is invisible. -/
theorem gram_segment {g : Table m} (sym : Symmetric g) (small : BelowThree g) :
    ∃ A : Table m, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ u : LaunchData m, gram u = A + t • g := by
  obtain ⟨k,l,p,q,rows⟩ := two_rows small
  let a := g k (front k)
  let b := g k (front l)
  let c := g l (front l)
  let L := 1 + |a| + |b| + |c|
  let extend (v : Fin (m+1) → ℝ) (j : Fin (2*m+1)) :=
    if h : j.val ≤ m then v ⟨j.val,by omega⟩ else 0
  have ext (v) (i : Fin (m+1)) : extend v (front i) = v i := by
    simp [extend,front,show i.val ≤ m by omega]
  refine ⟨fun i j => L * (p i * extend p j + q i * extend q j),?_⟩
  intro t ht ht'
  obtain ⟨f,e⟩ := coordinates (dominates ht ht'
    (show |a|+|b| < L by unfold L; linarith [abs_nonneg c]))
    (dominates ht ht' (show |c|+|b| < L by unfold L; linarith [abs_nonneg a]))
  let x := fun j => L * extend p j + t * g k j
  let y := fun j => L * extend q j + t * g l j
  have left (i) : x (front i) = (L+t*a)*p i + t*b*q i := by
    dsimp [x,a,b]
    rw [ext,sym k i,rows i (front k),sym l k]
    ring
  have right (i) : y (front i) = t*b*p i + (L+t*c)*q i := by
    dsimp [y,b,c]
    rw [ext,sym l i,rows i (front l)]
    ring
  refine ⟨fun j => f (x j) (y j),?_⟩
  funext i j
  simp only [gram,left,right,e,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [rows i j]
  unfold x y
  ring

end
end APulso.Interference.Cosine.Profile.Products
