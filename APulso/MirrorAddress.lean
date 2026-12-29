import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! For a planar output k, prescribe the two input lengths in order.
Axial reflection exchanges the two possible splits. On the integer
lattice its denominator gives the order of either reflected input
modulo the base frequencies. -/

namespace APulso.MirrorAddress

def dot {F : Type*} [Mul F] [Add F] (k p : F × F) := k.1*p.1 + k.2*p.2

def sq {F : Type*} [Mul F] [Add F] (k : F × F) := dot k k

def area {F : Type*} [Mul F] [Sub F] (k p : F × F) := k.1*p.2 - k.2*p.1

section Plane

variable {F : Type*} [Field F] {k : F × F}

/-- Reflection through the line spanned by the output. -/
def mirror (k p : F × F) : F × F :=
  (2*dot k p / sq k * k.1 - p.1, 2*dot k p / sq k * k.2 - p.2)

theorem dot_mirror (hk : sq k ≠ 0) (p : F × F) :
    dot k (mirror k p) = dot k p := by
  calc
    _ = 2*dot k p / sq k * sq k - dot k p := by simp only [mirror, sq, dot]; ring
    _ = _ := by rw [div_mul_cancel₀ _ hk]; ring

theorem area_mirror (k p : F × F) : area k (mirror k p) = -area k p := by
  simp only [area, mirror]
  ring

private theorem eq_of_coordinates (hk : sq k ≠ 0) {p r : F × F}
    (h₁ : dot k r = dot k p) (h₂ : area k r = area k p) : r = p := by
  apply Prod.ext <;> apply mul_left_cancel₀ hk
  · simp only [sq, dot, area] at h₁ h₂ ⊢
    linear_combination k.1*h₁ - k.2*h₂
  · simp only [sq, dot, area] at h₁ h₂ ⊢
    linear_combination k.2*h₁ + k.1*h₂

private theorem gram (k p : F × F) :
    sq k * sq p = dot k p ^ 2 + area k p ^ 2 := by
  simp only [sq, dot, area]
  ring

theorem sq_mirror (hk : sq k ≠ 0) (p : F × F) :
    sq (mirror k p) = sq p := by
  apply mul_left_cancel₀ hk
  rw [gram, dot_mirror hk, area_mirror, neg_sq, ← gram]

theorem mirror_sub (hk : sq k ≠ 0) (p : F × F) :
    mirror k (k-p) = k - mirror k p := by
  apply eq_of_coordinates hk
  · rw [dot_mirror hk, show dot k (k - mirror k p) = sq k - dot k (mirror k p)
      by simp only [dot, sq, Prod.fst_sub, Prod.snd_sub]; ring, dot_mirror hk]
    simp only [dot, sq, Prod.fst_sub, Prod.snd_sub]
    ring
  · rw [area_mirror, show area k (k - mirror k p) = -area k (mirror k p)
      by simp only [area, Prod.fst_sub, Prod.snd_sub]; ring, area_mirror]
    simp only [area, Prod.fst_sub, Prod.snd_sub]
    ring

/-- The two lengths separately determine the first endpoint up to
reflection. Equality only of the sum of their squares would not suffice. -/
theorem ordered_split [CharZero F] (hk : sq k ≠ 0) (p r : F × F) :
    sq r = sq p ∧ sq (k-r) = sq (k-p) ↔ r = p ∨ r = mirror k p := by
  constructor
  · rintro ⟨first, second⟩
    have same : dot k r = dot k p := by
      simp only [sq, dot, Prod.fst_sub, Prod.snd_sub] at first second ⊢
      linear_combination (first - second) / 2
    have h : area k r ^ 2 = area k p ^ 2 := by
      have gr := gram k r
      rw [first, same, gram] at gr
      exact (add_left_cancel gr).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
    · exact Or.inl (eq_of_coordinates hk same e)
    · exact Or.inr (eq_of_coordinates hk (same.trans (dot_mirror hk p).symm)
        (e.trans (area_mirror k p).symm))
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨sq_mirror hk p, by rw [← mirror_sub hk, sq_mirror hk]⟩

end Plane

abbrev Key := ℤ × ℤ

def embed (p : Key) : ℚ × ℚ := (p.1, p.2)

def address (k p : Key) := mirror (embed k) (embed p)

/-- At the n-th multiple the two coordinates are base frequencies. -/
def Returns (n : ℤ) (x : ℚ × ℚ) : Prop :=
  (∃ a : ℤ, n*x.1 = a) ∧ (∃ b : ℤ, n*x.2 = b)

theorem sq_pos {k : Key} (hk : k ≠ 0) : 0 < sq k := by
  have n : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
    by_contra! h
    exact hk (Prod.ext h.1 h.2)
  unfold sq dot
  rcases n with h | h
  · nlinarith only [sq_pos_of_ne_zero h, sq_nonneg k.2]
  · nlinarith only [sq_pos_of_ne_zero h, sq_nonneg k.1]

theorem sq_embed (k : Key) : sq (embed k) = ((sq k : ℤ) : ℚ) := by simp [sq, dot, embed]

theorem dot_embed (k p : Key) : dot (embed k) (embed p) = ((dot k p : ℤ) : ℚ) := by
  simp [dot, embed]

private theorem embed_nonzero {k : Key} (hk : k ≠ 0) : sq (embed k) ≠ 0 := by
  rw [sq_embed]
  exact_mod_cast (sq_pos hk).ne'

private theorem embed_sub (k p : Key) : embed (k-p) = embed k - embed p := by simp [embed]

theorem integral_iff (v : ℚ × ℚ) : Returns 1 v ↔ ∃ a : Key, embed a = v := by
  simp only [Returns, Int.cast_one, one_mul]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b), Prod.ext ha.symm hb.symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a.1,rfl⟩,⟨a.2,rfl⟩⟩

/-- Specialization to the original lattice. If the mirror is missing
there, only the original split remains. -/
theorem integer_split {k : Key} (hk : k ≠ 0) (p r : Key) :
    sq r = sq p ∧ sq (k-r) = sq (k-p) ↔ r = p ∨ embed r = address k p := by
  have h := ordered_split (embed_nonzero hk) (embed p) (embed r)
  have injective : embed r = embed p ↔ r = p := by simp [embed, Prod.ext_iff]
  rw [← embed_sub, ← embed_sub, sq_embed, sq_embed, sq_embed, sq_embed,
    Int.cast_inj, Int.cast_inj, injective] at h
  exact h

private theorem scalar_iff {d : ℤ} (hd : d ≠ 0) (n a x b : ℤ) :
    (∃ z : ℤ, (n : ℚ) * ((a : ℚ) / d * x - b) = z) ↔ d ∣ n*(a*x) := by
  have dh : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have eq : (n : ℚ) * ((a : ℚ) / d * x - b) =
      ((n*(a*x) : ℤ) : ℚ) / d - ((n*b : ℤ) : ℚ) := by
    push_cast
    ring
  rw [eq]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z + n*b, ?_⟩
    have h := (div_eq_iff dh).mp (sub_eq_iff_eq_add.mp hz)
    rw [mul_comm _ (d : ℚ)] at h
    exact_mod_cast h
  · rintro ⟨z, hz⟩
    refine ⟨z - n*b, ?_⟩
    rw [hz, Int.cast_mul, Int.cast_sub, mul_div_cancel_left₀ _ dh]

/-- Divisibility criterion for the n-th multiple, including n = 1. -/
theorem returns_iff {k : Key} (hk : k ≠ 0) (p : Key) (n : ℤ) :
    Returns n (address k p) ↔
      sq k ∣ n*(2*dot k p*k.1) ∧ sq k ∣ n*(2*dot k p*k.2) := by
  have d := (sq_pos hk).ne'
  rw [← scalar_iff d n (2*dot k p) k.1 p.1, ← scalar_iff d n (2*dot k p) k.2 p.2]
  simp only [Returns, address, mirror, dot_embed, sq_embed, Int.cast_mul, Int.cast_ofNat]
  rfl

theorem base_iff {k : Key} (hk : k ≠ 0) (p : Key) :
    Returns 1 (address k p) ↔
      sq k ∣ 2*dot k p*k.1 ∧ sq k ∣ 2*dot k p*k.2 := by
  simpa only [one_mul] using returns_iff hk p 1

/-- The numerator of the axial term, before subtracting p. -/
def numerator (k p : Key) : Key := (2*dot k p*k.1, 2*dot k p*k.2)

def common (k p : Key) : ℤ :=
  Int.gcd (sq k) (Int.gcd (numerator k p).1 (numerator k p).2)

/-- Order of the reflected frequency modulo the integer frequencies. -/
def order (k p : Key) := sq k / common k p

private theorem common_dvd (k p : Key) : common k p ∣ sq k := Int.gcd_dvd_left ..

private theorem common_pos {k : Key} (hk : k ≠ 0) (p : Key) : 0 < common k p :=
  Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ (sq_pos hk).ne')

theorem order_pos {k : Key} (hk : k ≠ 0) (p : Key) : 0 < order k p :=
  Int.ediv_pos_of_pos_of_dvd (sq_pos hk) (common_pos hk p).le (common_dvd k p)

theorem order_dvd (k p : Key) : order k p ∣ sq k :=
  ⟨common k p, (Int.ediv_mul_cancel (common_dvd k p)).symm⟩

private theorem dvd_mul_gcd (d n a b : ℤ) :
    d ∣ n * (Int.gcd a b : ℤ) ↔ d ∣ n*a ∧ d ∣ n*b := by
  constructor
  · intro h
    exact ⟨h.trans (mul_dvd_mul_left n (Int.gcd_dvd_left ..)),
      h.trans (mul_dvd_mul_left n (Int.gcd_dvd_right ..))⟩
  · rintro ⟨ha, hb⟩
    rw [Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc n b]
    exact Int.dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

/-- For a primitive output the two coordinate tests reduce to one. -/
theorem primitive_iff {k : Key} (hk : k ≠ 0) (primitive : Int.gcd k.1 k.2 = 1) (p : Key) :
    Returns 1 (address k p) ↔ sq k ∣ 2*dot k p := by
  rw [base_iff hk, ← dvd_mul_gcd, primitive, Int.natCast_one, mul_one]

/-- Only the coordinate axes and the two diagonals preserve the entire
square lattice under reflection. -/
theorem all_integral {k : Key} (hk : k ≠ 0) :
    (∀ p, Returns 1 (address k p)) ↔
      k.1 = 0 ∨ k.2 = 0 ∨ k.1 = k.2 ∨ k.1 = -k.2 := by
  constructor
  · intro h
    by_cases hx : k.1 = 0
    · exact Or.inl hx
    by_cases hy : k.2 = 0
    · exact Or.inr (Or.inl hy)
    have dv : sq k ∣ k.1^2 - k.2^2 := by
      rw [show k.1^2 - k.2^2 = 2*dot k (1,0)*k.1 - sq k by simp only [sq, dot]; ring]
      exact Int.dvd_sub ((base_iff hk _).mp (h (1,0))).1 (dvd_refl _)
    refine Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp ?_))
    rcases lt_trichotomy (k.1^2) (k.2^2) with lt | eq | gt
    · have rev : sq k ∣ k.2^2 - k.1^2 := by rw [← neg_sub]; exact dvd_neg.mpr dv
      have bad := Int.le_of_dvd (sub_pos.mpr lt) rev
      unfold sq dot at bad
      nlinarith only [bad, sq_pos_of_ne_zero hx]
    · exact eq
    · have bad := Int.le_of_dvd (sub_pos.mpr gt) dv
      unfold sq dot at bad
      nlinarith only [bad, sq_pos_of_ne_zero hy]
  · intro h p
    rw [base_iff hk]
    simp only [sq, dot]
    rcases h with e | e | e | e <;> rw [e]
    · exact ⟨⟨0, by ring⟩, ⟨2*p.2, by ring⟩⟩
    · exact ⟨⟨2*p.1, by ring⟩, ⟨0, by ring⟩⟩
    · exact ⟨⟨p.1+p.2, by ring⟩, ⟨p.1+p.2, by ring⟩⟩
    · exact ⟨⟨p.1-p.2, by ring⟩, ⟨p.2-p.1, by ring⟩⟩

theorem returns_order {k : Key} (hk : k ≠ 0) (p : Key) (n : ℤ) :
    Returns n (address k p) ↔ order k p ∣ n := by
  rw [returns_iff hk, ← dvd_mul_gcd]
  conv_rhs =>
    rw [← mul_dvd_mul_iff_right (common_pos hk p).ne', order, Int.ediv_mul_cancel (common_dvd k p)]
  unfold common
  rw [dvd_mul_gcd _ _ (sq k), and_iff_right (dvd_mul_left _ n)]
  rfl

/-- The sum returns to the base even if each reflected endpoint
separately requires a cover. -/
theorem address_pair {k : Key} (hk : k ≠ 0) (p : Key) :
    address k p + address k (k-p) = embed k := by
  rw [address, address, embed_sub, mirror_sub (embed_nonzero hk), add_sub_cancel]

private theorem returns_sub (n a : ℤ) (x : ℚ) :
    (∃ b : ℤ, (n : ℚ) * ((a : ℚ) - x) = b) ↔ ∃ b : ℤ, (n : ℚ) * x = b := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨n*a-b, by push_cast; linear_combination -hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨n*a-b, by push_cast; linear_combination -hb⟩

theorem returns_partner {k : Key} (hk : k ≠ 0) (p : Key) (n : ℤ) :
    Returns n (address k (k-p)) ↔ Returns n (address k p) := by
  rw [show address k (k-p) = embed k - address k p from
    eq_sub_of_add_eq (by rw [add_comm, address_pair hk])]
  exact and_congr (returns_sub n k.1 _) (returns_sub n k.2 _)

theorem order_partner {k : Key} (hk : k ≠ 0) (p : Key) :
    order k (k-p) = order k p := by
  apply Int.dvd_antisymm (order_pos hk _).le (order_pos hk _).le
  · rw [← returns_order hk, returns_partner hk, returns_order hk]
  · rw [← returns_order hk, ← returns_partner hk p, returns_order hk]

/-- Pairing integrally with v is periodicity under translation by 2πv. -/
def Period (x : ℚ × ℚ) (v : Key) : Prop := ∃ a : ℤ, dot x (embed v) = a

theorem period_iff {k : Key} (hk : k ≠ 0) (p v : Key) :
    Period (address k p) v ↔ sq k ∣ 2*dot k p*dot k v := by
  have h := scalar_iff (sq_pos hk).ne' 1 (2*dot k p) (dot k v) (dot p v)
  simp only [Int.cast_one, one_mul, Int.cast_mul, Int.cast_ofNat] at h
  have eq : dot (address k p) (embed v) = 2*dot (embed k) (embed p) / sq (embed k)
      * dot (embed k) (embed v) - dot (embed p) (embed v) := by
    simp only [address, mirror, dot]
    ring
  simp only [Period, eq, dot_embed, sq_embed]
  exact h

theorem axial_periods {k : Key} (hk : k ≠ 0) (p : Key) :
    Period (address k p) k ∧ Period (address k p) (-k.2,k.1) := by
  rw [period_iff hk, period_iff hk, show dot k (-k.2,k.1) = 0 by unfold dot; ring, mul_zero]
  exact ⟨dvd_mul_left _ _, dvd_zero _⟩

theorem period_partner {k : Key} (hk : k ≠ 0) (p v : Key) :
    Period (address k (k-p)) v ↔ Period (address k p) v := by
  rw [period_iff hk, period_iff hk]
  have e : 2*dot k (k-p)*dot k v = sq k*(2*dot k v) - 2*dot k p*dot k v := by
    simp only [sq, dot, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [e, dvd_sub_right (dvd_mul_right _ _)]

private theorem common_linear (k p v : Key) : common k p ∣ dot (numerator k p) v := by
  have g : common k p ∣ (Int.gcd (numerator k p).1 (numerator k p).2 : ℤ) :=
    Int.gcd_dvd_right ..
  exact Int.dvd_add (dvd_mul_of_dvd_left (g.trans (Int.gcd_dvd_left ..)) _)
    (dvd_mul_of_dvd_left (g.trans (Int.gcd_dvd_right ..)) _)

private theorem generator (k p : Key) :
    ∃ w : Key, ∃ z : ℤ, dot (numerator k p) w = common k p + sq k*z := by
  let a := (numerator k p).1
  let b := (numerator k p).2
  let d := sq k
  let g : ℤ := Int.gcd a b
  refine ⟨(Int.gcdA a b * Int.gcdB d g, Int.gcdB a b * Int.gcdB d g),
    -Int.gcdA d g, ?_⟩
  change a * (Int.gcdA a b * Int.gcdB d g) + b * (Int.gcdB a b * Int.gcdB d g) =
    ↑(Int.gcd d g) + d * -Int.gcdA d g
  have hg : g = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  linear_combination -(Int.gcdB d g) * hg - Int.gcd_eq_gcd_ab d g

/-- The integer periods form a sublattice of index exactly order k p.
One deck translation w generates all cosets, with unique representatives
0, w, …, (order k p − 1)w. -/
theorem period_representatives {k : Key} (hk : k ≠ 0) (p : Key) :
    ∃ w : Key, ∀ v : Key, ∃! i : ℤ, 0 ≤ i ∧ i < order k p ∧
      Period (address k p) (v - (i*w.1,i*w.2)) := by
  obtain ⟨w,z,hw⟩ := generator k p
  refine ⟨w, fun v => ?_⟩
  obtain ⟨x,hx⟩ := common_linear k p v
  have shift (i : ℤ) :
      Period (address k p) (v - (i*w.1,i*w.2)) ↔ order k p ∣ x-i := by
    have e : 2*dot k p*dot k (v - (i*w.1,i*w.2)) =
        common k p*(x-i) - sq k*(i*z) := by
      simp only [numerator, dot, Prod.fst_sub, Prod.snd_sub] at hw hx ⊢
      linear_combination hx - i*hw
    rw [period_iff hk, e, dvd_sub_left (dvd_mul_right _ _)]
    conv_rhs =>
      rw [← mul_dvd_mul_iff_left (common_pos hk p).ne', order, Int.mul_ediv_cancel' (common_dvd k p)]
  have pos := order_pos hk p
  refine ⟨x % order k p, ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos, ?_⟩, ?_⟩
  · rw [shift, Int.emod_def, sub_sub_cancel]
    exact dvd_mul_right _ _
  · rintro i ⟨lo,hi,h⟩
    obtain ⟨y,hy⟩ := (shift i).mp h
    rw [show x = i + order k p*y by linarith only [hy], Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt lo hi]

/-! The shortest pair at (2,1) in §1.28.2. -/

theorem five_address :
    address (2,1) (1,0) = (3/5,4/5) ∧ address (2,1) (1,1) = (7/5,1/5) := by
  norm_num [address, mirror, sq, dot, embed]

theorem five_order : order (2,1) (1,0) = 5 ∧ order (2,1) (1,1) = 5 := by decide

theorem five_period (v : Key) :
    Period (address (2,1) (1,0)) v ↔ 5 ∣ 2*v.1 + v.2 := by
  rw [period_iff (show ((2,1) : Key) ≠ 0 by decide)]
  norm_num [sq, dot]
  omega

/-- Here the two axial periods already generate the full period lattice. -/
theorem five_cover (v : Key) :
    Period (address (2,1) (1,0)) v ↔ ∃ a b : ℤ, v = (2*a-b, a+2*b) := by
  rw [five_period]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, 2*a-v.1, Prod.ext ?_ ?_⟩ <;> simp only <;> omega
  · rintro ⟨a,b,rfl⟩
    exact ⟨a, by simp only; ring⟩

/-- At this output the cover has exactly two unordered pairs of rate
three, even when the two lengths are not prescribed individually. -/
theorem five_rate (v : ℚ × ℚ) :
    Period v (2,1) ∧ Period v (-1,2) ∧ sq v + sq ((2,1)-v) = 3 ↔
      v = (1,0) ∨ v = (1,1) ∨ v = (3/5,4/5) ∨ v = (7/5,1/5) := by
  constructor
  · rintro ⟨⟨a,ha⟩, ⟨b,hb⟩, rate⟩
    have eq : (2*a-5)^2 + (2*b)^2 = 5 := by
      suffices (2*(a : ℚ)-5)^2 + (2*(b : ℚ))^2 = 5 by exact_mod_cast this
      rw [← ha, ← hb]
      norm_num [sq, dot, embed] at rate ⊢
      linear_combination 10*rate
    have choice : a = 2 ∨ a = 3 := by
      have lo : 1 < a := by
        by_contra! neg
        nlinarith only [neg, eq, sq_nonneg (a-1), sq_nonneg (2*b)]
      have hi : a < 4 := by
        by_contra! neg
        nlinarith only [neg, eq, sq_nonneg (a-4), sq_nonneg (2*b)]
      omega
    have sign : b = 1 ∨ b = -1 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rcases choice with e | e <;> rw [e] at eq <;> nlinarith only [eq]
    rcases choice with rfl | rfl <;> rcases sign with rfl | rfl <;>
      norm_num [dot, embed, Prod.ext_iff] at ha hb ⊢
    · right; right; left; constructor <;> linarith
    · left; constructor <;> linarith
    · right; left; constructor <;> linarith
    · right; right; right; constructor <;> linarith
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨2, by norm_num [dot, embed]⟩, ⟨-1, by norm_num [dot, embed]⟩,
        by norm_num [sq, dot]⟩
    · exact ⟨⟨3, by norm_num [dot, embed]⟩, ⟨1, by norm_num [dot, embed]⟩,
        by norm_num [sq, dot]⟩
    · exact ⟨⟨2, by norm_num [dot, embed]⟩, ⟨1, by norm_num [dot, embed]⟩,
        by norm_num [sq, dot]⟩
    · exact ⟨⟨3, by norm_num [dot, embed]⟩, ⟨-1, by norm_num [dot, embed]⟩,
        by norm_num [sq, dot]⟩

end APulso.MirrorAddress
