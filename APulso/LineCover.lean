import APulso.LineScale

/-! Two ways to select few rows in every dyadic band. One may take
all the rows on a short list of arithmetic lines, or a bounded number
of rows on every line in a fixed direction. -/

namespace APulso.LineCover
open Toromi.Sobolev Finset LineScale
open scoped Classical
noncomputable section

/-- The full step k is retained, including any common factor. -/
def Same (k p q : Lattice) : Prop := ∃ j : ℤ, p = q + j • k

def Covered (k : Lattice) (L : ℝ) (F : Finset Lattice) : Prop :=
  ∀ n : ℕ, ∃ Q : Finset Lattice, (Q.card : ℝ) ≤ L * (2:ℝ)^n ∧
    ∀ p ∈ band F n, ∃ q ∈ Q, Same k p q

def Sparse (k : Lattice) (L : ℝ) (F : Finset Lattice) : Prop :=
  ∀ (n : ℕ) (q : Lattice), (((band F n).filter fun p => Same k p q).card : ℝ) ≤ L

def cost (k : Lattice) (L : ℝ) := 343 * (radius k : ℝ) * L

variable {k : Lattice} {L M : ℝ} {F G : Finset Lattice}

private theorem axis (hk : k ≠ 0) :
    ∃ f : Lattice → ℤ, (∀ p, (f p).natAbs ≤ radius p) ∧
      ∀ p : Lattice, Function.Injective (fun j : ℤ => f (p + j • k)) := by
  have inj (a b : ℤ) (hb : b ≠ 0) : Function.Injective (fun j : ℤ => a+j*b) :=
    fun _ _ h => mul_right_cancel₀ hb (add_left_cancel h)
  by_cases h : k.1 ≠ 0
  · exact ⟨fun p => p.1, fun _ => le_max_left _ _, fun p => inj p.1 k.1 h⟩
  by_cases h' : k.2.1 ≠ 0
  · exact ⟨fun p => p.2.1, fun _ => (le_max_left _ _).trans (le_max_right _ _),
      fun p => inj p.2.1 k.2.1 h'⟩
  have h'' : k.2.2 ≠ 0 := fun e => hk (Prod.ext (not_ne_iff.mp h) (Prod.ext (not_ne_iff.mp h') e))
  exact ⟨fun p => p.2.2, fun _ => (le_max_right _ _).trans (le_max_right _ _),
    fun p => inj p.2.2 k.2.2 h''⟩

private theorem size {p : Lattice} {n : ℕ} (hp : p ∈ band F n) :
    radius p ≤ 2 * 2^n := by
  have cut : length p < 2 * (2:ℝ)^n := (mem_filter.mp hp).2.2
  exact_mod_cast ((radius_le p).trans cut.le)

/-- A nonconstant coordinate separates all the points on a line.
At step zero the line is a singleton. -/
theorem line (k q : Lattice) (F : Finset Lattice) (n : ℕ) :
    (((band F n).filter fun p => Same k p q).card : ℝ) ≤ 5 * (2:ℝ)^n := by
  let R := (2:ℕ)^n
  have rp : 0 < R := by unfold R; positivity
  suffices ((band F n).filter fun p => Same k p q).card ≤ 5*R by
    exact_mod_cast this
  by_cases hk : k = 0
  · apply le_trans _ (show 1 ≤ 5*R by omega)
    apply card_le_one.mpr
    intro p hp r hr
    obtain ⟨i, hi⟩ := (mem_filter.mp hp).2
    obtain ⟨j, hj⟩ := (mem_filter.mp hr).2
    simp [hi,hj,hk]
  obtain ⟨f,small,inj⟩ := axis hk
  let J := Icc (-(2*R : ℤ)) (2*R : ℤ)
  apply le_trans _ (show J.card ≤ 5*R by unfold J; rw [Int.card_Icc]; omega)
  apply card_le_card_of_injOn f
  · intro p hp
    have h : (f p).natAbs ≤ 2*R := (small p).trans (size (mem_filter.mp hp).1)
    exact mem_Icc.mpr (by omega)
  intro p hp r hr h
  obtain ⟨i, hi⟩ := (mem_filter.mp hp).2
  obtain ⟨j, hj⟩ := (mem_filter.mp hr).2
  rw [hi,hj] at h ⊢
  rw [show i = j from inj q h]

/-- The anchors and directions may both vary from line to line
and from one band to the next. -/
theorem varying {ι : Type*} (step anchor : ι → Lattice)
    (h : ∀ n : ℕ, ∃ Q : Finset ι, (Q.card : ℝ) ≤ L * (2:ℝ)^n ∧
      ∀ p ∈ band F n, ∃ a ∈ Q, Same (step a) p (anchor a)) : Thin (5*L) F := by
  intro n
  obtain ⟨Q,small,hit⟩ := h n
  let rows (a : ι) := (band F n).filter fun p => Same (step a) p (anchor a)
  have sub : band F n ⊆ Q.biUnion rows := by
    intro p hp
    obtain ⟨a,ha,m⟩ := hit p hp
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hp,m⟩⟩
  have count := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at count
  refine count.trans ((sum_le_sum fun a _ => line (step a) (anchor a) F n).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ 5 * (2:ℝ)^n)).trans_eq ?_
  rw [Nat.mul_comm 2 n, pow_mul]
  ring

theorem Covered.thin (h : Covered k L F) : Thin (5*L) F :=
  varying (fun _ => k) id h

private theorem move_radius (p k : Lattice) (j : ℕ) :
    radius (p + (j:ℤ) • k) ≤ radius p + j * radius k := by
  have tri (a b : Lattice) : radius (a+b) ≤ radius a + radius b := by
    simp only [radius, Prod.fst_add, Prod.snd_add]
    have u := Int.natAbs_add_le a.1 b.1
    have v := Int.natAbs_add_le a.2.1 b.2.1
    have w := Int.natAbs_add_le a.2.2 b.2.2
    omega
  refine (tri _ _).trans_eq ?_
  simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.natAbs_mul,
    Int.natAbs_natCast, Nat.mul_max_mul_left]

private def move (k : Lattice) (x : Lattice × ℕ) := x.1 + (x.2:ℤ) • k

/-- At a given destination, the starting point recovers the shift.
All the starting points lie on the same arithmetic line. -/
private theorem fiber (h : Sparse k L F) (hk : k ≠ 0) (n N : ℕ) (q : Lattice) :
    ((((band F n ×ˢ range N).filter fun x => move k x = q).card) : ℝ) ≤ L := by
  refine le_trans (Nat.cast_le.mpr ?_) (h n q)
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨hx,rx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨(mem_product.mp hx).1, -(x.2:ℤ), ?_⟩
    rw [← rx, move, neg_smul, add_neg_cancel_right]
  obtain ⟨f,_,inj⟩ := axis hk
  intro x hx y hy eq
  have u := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [move,move,eq] at u
  refine Prod.ext eq ?_
  exact_mod_cast inj y.1 (congrArg f u)

private theorem spread (h : Sparse k L F) (hk : k ≠ 0) (n : ℕ) :
    let R := (2:ℕ)^n
    let N := R / radius k + 1
    ((band F n).card : ℝ) * N ≤ 343 * (R:ℝ)^3 * L := by
  intro R N
  have hr : 0 < R := by unfold R; positivity
  have nn : 0 ≤ L := (Nat.cast_nonneg _).trans (h n 0)
  have sub : Set.MapsTo (move k) (↑(band F n ×ˢ range N)) (↑(cube (3*R))) := by
    intro x hx
    obtain ⟨hp,hj⟩ := mem_product.mp hx
    have j : x.2 ≤ R / radius k := Nat.le_of_lt_succ (mem_range.mp hj)
    have bound := (Nat.mul_le_mul_right _ j).trans (Nat.div_mul_le_self R (radius k))
    have a : radius x.1 ≤ 2*R := size hp
    exact (mem_cube _ _).mpr ((move_radius ..).trans (by omega))
  have vol : ((cube (3*R)).card : ℝ) ≤ 343 * (R:ℝ)^3 := by
    rw [card_cube]
    calc
      _ ≤ (((7*R : ℕ) : ℝ))^3 := by
        exact_mod_cast Nat.pow_le_pow_left (show 2*(3*R)+1 ≤ 7*R by omega) 3
      _ = _ := by push_cast; ring
  have count := congrArg Nat.cast (α := ℕ) (β := ℝ) (card_eq_sum_card_fiberwise sub)
  rw [card_product, card_range, Nat.cast_mul, Nat.cast_sum] at count
  refine count.trans_le ((sum_le_sum fun q _ => fiber h hk n N q).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right vol nn

/-- Spread a band of radius R along k by every nonnegative step
whose displacement has radius at most R. The loss is linear in
the radius of k even for a nonprimitive step. -/
theorem Sparse.thin (h : Sparse k L F) (hk : k ≠ 0) : Thin (cost k L) F := by
  intro n
  let R := (2:ℕ)^n
  let N := R / radius k + 1
  have rp : 0 < radius k := by
    by_contra! e
    unfold radius at e
    exact hk (Prod.ext (by change k.1 = 0; omega)
      (Prod.ext (by change k.2.1 = 0; omega) (by change k.2.2 = 0; omega)))
  have rt : (R:ℝ) ≤ N * (radius k:ℝ) := by
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ R rp).le
  apply le_of_mul_le_mul_right _ (by unfold R; positivity : (0:ℝ) < R)
  refine (mul_le_mul_of_nonneg_left rt (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (spread h hk n) (Nat.cast_nonneg _)).trans_eq ?_
  change 343 * (R:ℝ)^3 * L * (radius k:ℝ) = cost k L * (2:ℝ)^(2*n) * R
  rw [Nat.mul_comm 2 n,pow_mul]
  unfold cost R
  push_cast
  ring

theorem union (a : Thin L F) (b : Thin M G) : Thin (L+M) (F ∪ G) := by
  intro n
  have sub : band (F ∪ G) n = band F n ∪ band G n := filter_union _ _ _
  rw [sub,add_mul]
  exact le_trans (by exact_mod_cast card_union_le (band F n) (band G n)) (add_le_add (a n) (b n))

theorem combined (a : Covered k L F) (b : Sparse k M G) (hk : k ≠ 0) :
    Thin (5*L + cost k M) (F ∪ G) :=
  union a.thin (b.thin hk)

end
end APulso.LineCover
