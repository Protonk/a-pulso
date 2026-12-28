import APulso.LineFamily

/-! A third collinear table fills the segment on the original record.
The right-hand columns must participate even when the front degenerates. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section
variable {m N : ℕ}

/-- A squared length of a linear combination of two front entries is
nonnegative. When it vanishes so does the combination of whole rows. -/
def Compatible (g : Table m) : Prop :=
  ∀ (i k : Fin (m+1)) (t : ℝ),
    let a := g i (front i) - 2 * t * g i (front k) + t^2 * g k (front k)
    0 ≤ a ∧ (a = 0 → ∀ j, g i j = t * g k j)

theorem compatible_gram (u : LaunchData m) : Compatible (gram u) := by
  intro i k t
  dsimp only
  have e : gram u i (front i) - 2*t*gram u i (front k) + t^2*gram u k (front k) =
      ((u (front i)).re - t * (u (front k)).re)^2 +
        ((u (front i)).im - t * (u (front k)).im)^2 := by
    simp [gram,bracket,Complex.mul_re]
    ring
  rw [e]
  refine ⟨by positivity,?_⟩
  intro h j
  have z := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  have x := sub_eq_zero.mp (sq_eq_zero_iff.mp z.1)
  have y := sub_eq_zero.mp (sq_eq_zero_iff.mp z.2)
  simp [gram,bracket,Complex.mul_re,x,y]
  ring

private theorem compatible_mix {g h : Table m} (a : Compatible g) (b : Compatible h)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Compatible (x • g + y • h) := by
  intro i k t
  let q (f : Table m) := f i (front i) - 2*t*f i (front k) + t^2*f k (front k)
  have e : q (x • g + y • h) = x * q g + y * q h := by
    simp only [q,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have A : 0 ≤ x * q g := mul_nonneg hx (a i k t).1
  have B : 0 ≤ y * q h := mul_nonneg hy (b i k t).1
  refine ⟨(add_nonneg A B).trans_eq e.symm,?_⟩
  intro h0 j
  change q _ = 0 at h0
  rw [e] at h0
  have first : x * g i j = t * (x * g k j) := by
    rcases mul_eq_zero.mp (show x * q g = 0 by linarith only [A,B,h0]) with z|z
    · simp [z]
    rw [(a i k t).2 z j,mul_left_comm]
  have second : y * h i j = t * (y * h k j) := by
    rcases mul_eq_zero.mp (show y * q h = 0 by linarith only [A,B,h0]) with z|z
    · simp [z]
    rw [(b i k t).2 z j,mul_left_comm]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,first,second,mul_add]

/-- Eliminate one positive pivot. If none is left, the vanishing
squared lengths already force all remaining entries to vanish. -/
theorem gram_of_compatible {g : Table m} (sym : Symmetric g) (small : BelowThree g)
    (good : Compatible g) : ∃ u : LaunchData m, gram u = g := by
  by_cases nonzero : ∃ k, 0 < g k (front k)
  swap
  · push Not at nonzero
    refine ⟨fun _ => 0,?_⟩
    funext i j
    have h := good i i 0
    simp only [mul_zero,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero] at h
    simp [gram,bracket,h.2 (le_antisymm (nonzero i) h.1) j]
  obtain ⟨k,ha⟩ := nonzero
  let a := g k (front k)
  let P (i) (j) := g i j - g i (front k) / a * g k j
  have pos (i) : 0 ≤ P i (front i) ∧ (P i (front i) = 0 → ∀ j, P i j = 0) := by
    have q := good i k (g i (front k)/a)
    have e : g i (front i) - 2 * (g i (front k)/a) * g i (front k) +
        (g i (front k)/a)^2 * g k (front k) = P i (front i) := by
      unfold P a
      rw [sym k i]
      field_simp
      ring
    dsimp only at q
    rw [e] at q
    exact ⟨q.1,fun z j => sub_eq_zero.mpr (q.2 z j)⟩
  suffices ∃ f : Fin (2*m+1) → ℝ, ∀ i j, f (front i) * f j = P i j by
    obtain ⟨f,h⟩ := this
    refine ⟨fun j => ⟨g k j / Real.sqrt a,f j⟩,?_⟩
    funext i j
    simp [gram,bracket,Complex.mul_re,div_mul_div_comm,← pow_two,Real.sq_sqrt
      (show 0 ≤ a from ha.le),sym k i,h,P]
    ring
  by_cases second : ∃ l, 0 < P l (front l)
  swap
  · push Not at second
    exact ⟨fun _ => 0,fun i j => by
      rw [(pos i).2 (le_antisymm (second i) (pos i).1),mul_zero]⟩
  obtain ⟨l,hb⟩ := second
  refine ⟨fun j => P l j / Real.sqrt (P l (front l)),?_⟩
  intro i j
  rw [div_mul_div_comm,← pow_two,Real.sq_sqrt hb.le,div_eq_iff hb.ne']
  have e := small ![k,l,i] ![front k,front l,j]
  simp [Matrix.det_fin_three, sym k l, sym i l] at e
  unfold P a
  rw [sym k i,sym k l]
  field_simp
  linear_combination -g k (front k) * e

/-- Three collinear launch tables fill a whole interval of their own record. -/
theorem segment_on_record {u v w : LaunchData m} {t : ℝ} (ht : t ≠ 0) (ht' : t ≠ 1)
    (line : gram u - gram w = t • (gram v - gram w))
    (same : readings N v = readings N w) {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 1) :
    ∃ a : LaunchData m, gram a = gram w + s • (gram v - gram w) ∧
      readings N a = readings N w := by
  have sym : Symmetric (s • gram v + (1-s) • gram w) := by
    intro i k
    simp [gram,bracket,Complex.mul_re]
    ring
  obtain ⟨a,h⟩ := gram_of_compatible sym (belowThree_affine ht ht' line s (1-s))
    (compatible_mix (compatible_gram v) (compatible_gram w) lo (sub_nonneg.mpr hi))
  have e : gram a = gram w + s • (gram v - gram w) := by rw [h]; module
  refine ⟨a,e,?_⟩
  unfold readings at *
  rw [e,map_add,map_smul,map_sub,same,sub_self,smul_zero,add_zero]

/-- A direction, with no record prescribed, occurs in a straight triple
exactly when it passes the three-minor test, symmetry and the readings. -/
theorem straight_iff {g : Table m} :
    (Symmetric g ∧ measure m N g = 0 ∧ BelowThree g) ↔
    ∃ u v w : LaunchData m, ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧
      gram v - gram w = g ∧ gram u - gram w = t • g ∧
      readings N v = readings N w ∧ readings N u = readings N w := by
  constructor
  · rintro ⟨sym,zero,small⟩
    obtain ⟨A,h⟩ := gram_segment sym small
    obtain ⟨w,hw⟩ := h 0 le_rfl zero_le_one
    obtain ⟨v,hv⟩ := h 1 zero_le_one le_rfl
    obtain ⟨u,hu⟩ := h (1/2) (by norm_num) (by norm_num)
    refine ⟨u,v,w,1/2,by norm_num,by norm_num,?_⟩
    simp [readings,hv,hw,hu,zero]
  rintro ⟨u,v,w,t,ht,ht',rfl,h,r,_⟩
  exact ⟨(invisible_diff r).1,(invisible_diff r).2.2,belowThree_of_line ht ht' h⟩

/-- Recognize a table without guessing the launch coordinates. -/
def LaunchTable (g : Table m) := Symmetric g ∧ BelowThree g ∧ Compatible g

theorem launchTable_iff {g : Table m} : LaunchTable g ↔ ∃ u : LaunchData m, gram u = g := by
  constructor
  · exact fun h => gram_of_compatible h.1 h.2.1 h.2.2
  rintro ⟨u,rfl⟩
  refine ⟨?_,?_,compatible_gram u⟩
  · intro i j
    simp [gram,bracket,Complex.mul_re]
    ring
  have e : gram u - gram u = (2 : ℝ) • (gram u - gram u) := by simp
  simpa using belowThree_affine (by norm_num) (by norm_num) e 1 0

end
end APulso.Interference.Cosine.Profile.Products
