import APulso.ThreeTables

/-! Common planar shifts of the outer products of (1,0), (0,1), (a,b).
The three transverse summands of a larger placement can stay fixed. -/

namespace APulso.Interference.Cosine.Profile.Products.Triangle
noncomputable section
variable {a b x z y : ℝ}

/-- The symmetric array with rows (x,z), (z,y) is a nonzero outer product. -/
def Outer (x z y : ℝ) : Prop :=
  ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ x = u^2 ∧ z = u*v ∧ y = v^2

theorem Outer.det (h : Outer x z y) : x*y = z^2 := by
  obtain ⟨u,v,_,rfl,rfl,rfl⟩ := h
  ring

theorem Outer.of_det (pos : 0 < x) (det : x*y = z^2) : Outer x z y := by
  have ne := (Real.sqrt_pos.mpr pos).ne'
  refine ⟨Real.sqrt x,z / Real.sqrt x,Or.inl ne,(Real.sq_sqrt pos.le).symm,
    (mul_div_cancel₀ z ne).symm,?_⟩
  rw [div_pow,Real.sq_sqrt pos.le,eq_div_iff pos.ne',mul_comm,det]

/-- The same nonzero symmetric shift works for all three points. -/
def Rival (a b x z y : ℝ) : Prop :=
  (x ≠ 0 ∨ z ≠ 0 ∨ y ≠ 0) ∧ Outer (1+x) z y ∧ Outer x z (1+y) ∧
    Outer (a^2+x) (a*b+z) (b^2+y)

def gap (a b : ℝ) : ℝ := (a^2+b^2-1)^2 - (2*a*b)^2

/-- The first two determinant equations tie the diagonals together.
The third fixes the slope z/x, leaving at most one nonzero shift. -/
theorem rival_iff (hab : a*b ≠ 0) :
    Rival a b x z y ↔ 0 < gap a b ∧ x = (2*a*b)^2 / gap a b ∧
      z = (a^2+b^2-1)*(2*a*b) / gap a b ∧ y = x := by
  have hn : 2*a*b ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hab
  have hp := sq_pos_of_ne_zero hn
  constructor
  · rintro ⟨nonzero,h₁,h₂,h₃⟩
    have : y = x := by linear_combination h₁.det - h₂.det
    subst y
    have pos : 0 < x := by
      obtain ⟨u,v,_,hu,_⟩ := h₂
      refine lt_of_le_of_ne (hu.symm ▸ sq_nonneg u) ?_
      rintro rfl
      have : z = 0 := by nlinarith only [h₁.det]
      simp [this] at nonzero
    have slope : (a^2+b^2-1)*x = 2*a*b*z := by linear_combination h₃.det - h₁.det
    have eq : x * gap a b = (2*a*b)^2 := by
      apply mul_right_cancel₀ pos.ne'
      unfold gap
      linear_combination ((a^2+b^2-1)*x+2*a*b*z)*slope - (2*a*b)^2*h₁.det
    have hg := pos_of_mul_pos_right (eq.symm ▸ hp : 0 < x * gap a b) pos.le
    refine ⟨hg,(eq_div_iff hg.ne').mpr eq,(eq_div_iff hg.ne').mpr ?_,rfl⟩
    apply mul_left_cancel₀ hn
    linear_combination (a^2+b^2-1)*eq - gap a b*slope
  · rintro ⟨hg,rfl,rfl,rfl⟩
    let t := (2*a*b)^2 / gap a b
    let w := (a^2+b^2-1)*(2*a*b) / gap a b
    have pos : 0 < t := div_pos hp hg
    have slope : (a^2+b^2-1)*t = 2*a*b*w := by unfold t w; ring
    have det : (1+t)*t = w^2 := by
      unfold t w
      field_simp
      unfold gap
      ring
    refine ⟨Or.inl pos.ne',Outer.of_det (by change 0 < 1+t; positivity) det,
      Outer.of_det pos (by rw [mul_comm]; exact det),Outer.of_det (add_pos_of_nonneg_of_pos
        (sq_nonneg a) pos) ?_⟩
    change (a^2+t)*(b^2+t) = (a*b+w)^2
    linear_combination det + slope

/-- A rival exists precisely when one of the lengths |a|, |b|, 1
exceeds the sum of the other two. Equality gives no rival. -/
theorem exists_rival_iff (hab : a*b ≠ 0) :
    (∃ x z y, Rival a b x z y) ↔ 1 + |b| < |a| ∨ 1 + |a| < |b| ∨ |a| + |b| < 1 := by
  have pos : (∃ x z y, Rival a b x z y) ↔ 0 < gap a b := by
    constructor
    · rintro ⟨x,z,y,h⟩
      exact ((rival_iff hab).mp h).1
    · exact fun hg => ⟨_,_,_,(rival_iff hab).mpr ⟨hg,rfl,rfl,rfl⟩⟩
  rw [pos,gap,sub_pos,sq_lt_sq,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),
    lt_abs,← or_assoc]
  have left : 1 < (|a|-|b|)^2 ↔ 1 + |b| < |a| ∨ 1 + |a| < |b| := by
    rw [← one_pow 2,sq_lt_sq,abs_one,lt_abs,one_pow,neg_sub,lt_sub_iff_add_lt,
      lt_sub_iff_add_lt]
  have right : (|a|+|b|)^2 < 1 ↔ |a|+|b| < 1 := by
    simpa only [one_pow,abs_one,abs_of_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b))]
      using (sq_lt_sq (a := |a|+|b|) (b := 1))
  rw [← left,← right]
  apply or_congr <;> constructor <;> intro h <;> nlinarith only [h,sq_abs a,sq_abs b]

open ThreeRows
variable {m : ℕ}

abbrev Column (m : ℕ) := Fin (2*m+1) → ℝ

def launch (p q : Column m) (u v : ℝ) (r : Column m) : LaunchData m :=
  fun j => ⟨u*p j+v*q j,r j⟩

/-- One change of planar coordinates works for every transverse column. -/
def Moves (p q : Column m) (D : Table m) (u v : ℝ) : Prop :=
  ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ r, gram (launch p q s t r) = gram (launch p q u v r) + D

/-- The rival acts on all three launch tables, leaving their imaginary
columns free. Independence is required only on the front rows of p,q. -/
theorem Rival.lift (h : Rival a b x z y) {p q : Column m} {i j : Fin (m+1)}
    (ind : p (front i)*q (front j) - p (front j)*q (front i) ≠ 0) :
    ∃ D : Table m, D ≠ 0 ∧ Moves p q D 1 0 ∧ Moves p q D 0 1 ∧ Moves p q D a b := by
  let D : Table m := fun k l => x*p (front k)*p l +
    z*(p (front k)*q l+q (front k)*p l) + y*q (front k)*q l
  obtain ⟨ne,h₁,h₂,h₃⟩ := h
  have moves (u v : ℝ) (h : Outer (u^2+x) (u*v+z) (v^2+y)) : Moves p q D u v := by
    obtain ⟨s,t,st,hs,hst,ht⟩ := h
    refine ⟨s,t,st,fun r => ?_⟩
    funext k l
    simp [gram,bracket,Complex.mul_re,launch,D]
    linear_combination -p (front k)*p l*hs -
      (p (front k)*q l+q (front k)*p l)*hst - q (front k)*q l*ht
  refine ⟨D,?_,moves 1 0 (by simpa using h₁),moves 0 1 (by simpa using h₂),moves a b h₃⟩
  intro zero
  have van (k l) : D k (front l) = 0 := by rw [zero]; rfl
  have : x = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ind)
    unfold D at van
    linear_combination q (front j)^2*van i i - 2*q (front i)*q (front j)*van i j +
      q (front i)^2*van j j
  subst x
  have hz : z = 0 := by nlinarith only [h₂.det]
  have hy : y = 0 := by simpa [hz] using h₁.det
  simp [hy,hz] at ne

/-- Exchanging the two coefficients on y² − x² = 1 adds the same
table for every point of the curve and every imaginary part. -/
def exchange (p q : Column m) : Table m :=
  fun i j => p (front i) * p j - q (front i) * q j

theorem exchange_gram (p q r : Column m) (h : y^2 - x^2 = 1) :
    gram (launch p q y x r) = gram (launch p q x y r) + exchange p q := by
  funext i j
  simp [gram,bracket,Complex.mul_re,launch,exchange]
  linear_combination (p (front i)*p j - q (front i)*q j) * h

theorem exchange_centre {p q : Column m} (hp : p 0 = 1) (hq : q 0 = 0) :
    exchange p q 0 0 = 1 := by
  change p 0 * p 0 - q 0 * q 0 = 1
  rw [hp,hq]
  norm_num

theorem exchange_readings (p q r s : Column m) (h : y^2 - x^2 = 1)
    (k : b^2 - a^2 = 1) (N : ℕ) :
    readings N (launch p q y x r) - readings N (launch p q b a s) =
      readings N (launch p q x y r) - readings N (launch p q a b s) := by
  unfold readings
  rw [exchange_gram p q r h,exchange_gram p q s k,map_add,map_add,add_sub_add_right_eq_sub]

example : Rival 3 1 (4/5) (6/5) (4/5) := by
  rw [rival_iff (by norm_num)]
  norm_num [gap]

example : ¬ ∃ x z y, Rival 2 1 x z y := by
  rw [exists_rival_iff (by norm_num)]
  norm_num

end
end APulso.Interference.Cosine.Profile.Products.Triangle
