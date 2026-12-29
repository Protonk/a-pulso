import APulso.QuietCross

/-! At one output and one decay rate, all pairs are diameters of a
common sphere. Crossing two different diameters strictly decreases the
squared separation. The support need not be finite. -/

namespace APulso.Diameters
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot FourierProducts Finset
noncomputable section

def gap (p q : Lattice) : ℕ :=
  (p.1-q.1).natAbs ^ 2 + (p.2.1-q.2.1).natAbs ^ 2 + (p.2.2-q.2.2).natAbs ^ 2

private theorem coords (p : Lattice) :
    length p ^ 2 = (p.1 : ℝ)^2 + (p.2.1 : ℝ)^2 + (p.2.2 : ℝ)^2 := by
  norm_num [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three,
    Matrix.cons_val_two]

theorem gap_eq (p q : Lattice) : (gap p q : ℝ) = length (p-q) ^ 2 := by
  simp only [gap, coords, Prod.fst_sub, Prod.snd_sub, Nat.cast_add, Nat.cast_pow,
    Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_sub]

theorem rate_gap (p q : Lattice) :
    (gap p q : ℝ) + length (p+q) ^ 2 = 2 * (length p ^ 2 + length q ^ 2) := by
  simp only [gap_eq, coords, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Int.cast_add, Int.cast_sub]
  ring

theorem cross_sum {p q r s : Lattice} (out : p+q = r+s)
    (rate : length p ^ 2 + length q ^ 2 = length r ^ 2 + length s ^ 2) :
    gap p r + gap p s = gap p q := by
  have es : s = p + q - r := by rw [out]; abel
  subst s
  suffices ((gap p r : ℝ) + gap p (p + q - r) = gap p q) by exact_mod_cast this
  simp only [gap_eq, coords, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Int.cast_add, Int.cast_sub] at rate ⊢
  linarith only [rate]

private theorem gap_pos {p q : Lattice} (ne : p ≠ q) : 0 < gap p q := by
  have pos : 0 < (gap p q : ℝ) := by
    rw [gap_eq]
    exact sq_pos_of_pos (zero_lt_one.trans_le (frequency_gap (sub_ne_zero.mpr ne)))
  exact_mod_cast pos

/-- Same output and rate, but a different unordered pair. -/
theorem shorter {p q r s : Lattice} (out : p+q = r+s)
    (rate : length p ^ 2 + length q ^ 2 = length r ^ 2 + length s ^ 2)
    (pr : p ≠ r) (ps : p ≠ s) :
    gap p r < gap p q ∧ gap p s < gap p q ∧ gap q r < gap p q ∧ gap q s < gap p q := by
  have qr : q ≠ r := fun e => ps (by subst r; exact add_right_cancel (out.trans (add_comm _ _)))
  have qs : q ≠ s := fun e => pr (by subst s; exact add_right_cancel out)
  have rev : gap p q = gap q p := by
    have h := rate_gap q p
    rw [add_comm q, add_comm (length q ^ 2)] at h
    exact_mod_cast (show (gap p q : ℝ) = gap q p by linarith only [h, rate_gap p q])
  have cp := cross_sum out rate
  have cq := cross_sum ((add_comm q p).trans out) ((add_comm _ _).trans rate)
  have a := gap_pos pr
  have b := gap_pos ps
  have c := gap_pos qr
  have d := gap_pos qs
  omega

/-- The transported endpoint indexes an ordered representation. -/
def ends (k : Lattice) (ρ : ℝ) : Finset Lattice :=
  (cube ⌊Real.sqrt ρ⌋₊).filter fun q => incomingDecay k q = ρ

theorem mem_ends {k q : Lattice} {ρ : ℝ} :
    q ∈ ends k ρ ↔ incomingDecay k q = ρ := by
  rw [ends, mem_filter, and_iff_right_iff_imp]
  intro eq
  rw [← eq]
  apply (mem_cube _ _).mpr
  refine Nat.le_floor ((radius_le q).trans ?_)
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

def grouped (u : State) (k : Lattice) (ρ : ℝ) : CVec :=
  ∑ q ∈ ends k ρ, incoming u k q

theorem twice (u : State) (k : Lattice) (ρ : ℝ) :
    ∑ q ∈ ends k ρ, combined u (k-q) q = grouped u k ρ + grouped u k ρ := by
  simp only [combined, sub_add_cancel, sum_add_distrib, grouped]
  congr 1
  refine sum_bij (fun q _ => k-q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    rwa [mem_ends, reversed, ← mem_ends]
  · exact fun _ _ _ _ eq => sub_right_inj.mp eq
  · intro q hq
    exact ⟨k-q, by rwa [mem_ends, reversed, ← mem_ends], sub_sub_cancel _ _⟩

theorem occupied {u : State} {p q : Lattice} (active : combined u p q ≠ 0) :
    u.val p ≠ 0 ∧ u.val q ≠ 0 ∧ p ≠ q := by
  rw [combined_eq] at active
  refine ⟨fun h => active ?_, fun h => active ?_, fun h => active ?_⟩
  · simp [both, h, projection]
  · simp [both, h, projection]
  · subst q
    simp [both, factor, u.property.1.2.2, projection]

/-- If the whole rate vanishes, at least one other unordered pair
has a nonzero contribution. No individual negative is presumed. -/
theorem companion {u : State} {p q : Lattice} (active : combined u p q ≠ 0)
    (zero : grouped u (p+q) (length p ^ 2 + length q ^ 2) = 0) :
    ∃ r s : Lattice, p+q = r+s ∧
      length p ^ 2 + length q ^ 2 = length r ^ 2 + length s ^ 2 ∧
      p ≠ r ∧ p ≠ s ∧ combined u r s ≠ 0 := by
  let k := p+q
  let ρ := length p ^ 2 + length q ^ 2
  have ne := (occupied active).2.2
  have two : ({p,q} : Finset Lattice) ⊆ ends k ρ := by
    intro x hx
    rw [mem_ends]
    rcases mem_insert.mp hx with e | h
    · simp [e, k, ρ, incomingDecay, add_comm]
    · simp [mem_singleton.mp h, k, ρ, incomingDecay]
  by_contra! no
  have only : ∑ x ∈ ({p,q} : Finset Lattice), combined u (k-x) x =
      ∑ x ∈ ends k ρ, combined u (k-x) x := by
    apply sum_subset two
    intro x hx notin
    simp only [mem_insert, mem_singleton, not_or] at notin
    have out : p+q = k-x+x := (sub_add_cancel k x).symm
    exact no (k-x) x out (mem_ends.mp hx).symm
      (fun h => notin.2 (add_left_cancel (by rw [← h] at out; exact out.symm))) (Ne.symm notin.1)
  rw [sum_insert (by simpa using ne), sum_singleton, twice] at only
  have symm : combined u q p = combined u p q := by
    unfold combined
    rw [add_comm q p, add_comm]
  simp only [k, ρ, add_sub_cancel_left, add_sub_cancel_right, symm, zero, add_zero] at only
  exact active (by rw [← two_smul ℝ, smul_eq_zero] at only; exact only.resolve_left (by norm_num))

/-- Unequal lengths need no further hypothesis on the remaining diameters. -/
theorem unequal_descent {u : State} {p q : Lattice} (active : combined u p q ≠ 0)
    (diff : length p ^ 2 ≠ length q ^ 2)
    (zero : grouped u (p+q) (length p ^ 2 + length q ^ 2) = 0) :
    ∃ x y, combined u x y ≠ 0 ∧ gap x y < gap p q := by
  obtain ⟨r,s,out,rate,pr,ps,other⟩ := companion active zero
  obtain ⟨a,b,c,d⟩ := shorter out rate pr ps
  obtain ⟨hp,hq,_⟩ := occupied active
  obtain ⟨hr,hs,_⟩ := occupied other
  by_contra! quiet
  have van (x y) (lt : gap x y < gap p q) : combined u x y = 0 :=
    by_contra fun ne => (quiet x y ne).not_gt lt
  exact active (quiet_cross hp hq hr hs out rate (Or.inl diff) (van p r a) (van p s b)
    (van q r c) (van q s d))

/-- The ambient support may be infinite. -/
theorem least {u : State} {p q : Lattice} (active : combined u p q ≠ 0) :
    ∃ x y, combined u x y ≠ 0 ∧ gap x y ≤ gap p q ∧
      ∀ r s, combined u r s ≠ 0 → gap x y ≤ gap r s := by
  classical
  have live : ∃ n : ℕ, ∃ r s, combined u r s ≠ 0 ∧ gap r s = n :=
    ⟨_,p,q,active,rfl⟩
  obtain ⟨x,y,hx,eq⟩ := Nat.find_spec live
  exact ⟨x,y,hx,eq.le.trans (Nat.find_min' live ⟨p,q,active,rfl⟩),
    fun r s ne => eq.le.trans (Nat.find_min' live ⟨r,s,ne,rfl⟩)⟩

/-- No other occupied diameter in this class uses mixed lengths
when the chosen active pair is shortest. The remaining case has
all four keys on the same sphere about the origin. -/
theorem same_sphere {u : State} {p q r s : Lattice}
    (active : combined u p q ≠ 0)
    (first : ∀ x y, combined u x y ≠ 0 → gap p q ≤ gap x y)
    (out : p+q = r+s)
    (rate : length p ^ 2 + length q ^ 2 = length r ^ 2 + length s ^ 2)
    (pr : p ≠ r) (ps : p ≠ s) (hr : u.val r ≠ 0) (hs : u.val s ≠ 0) :
    length p ^ 2 = length q ^ 2 ∧ length p ^ 2 = length r ^ 2 ∧
    length p ^ 2 = length s ^ 2 := by
  have van (x y) (lt : gap x y < gap p q) : combined u x y = 0 :=
    by_contra fun ne => (first x y ne).not_gt lt
  obtain ⟨a,b,c,d⟩ := shorter out rate pr ps
  obtain ⟨hp,hq,_⟩ := occupied active
  have both : ¬ (length p ^ 2 ≠ length q ^ 2 ∨ length r ^ 2 ≠ length s ^ 2) :=
    fun diff => active (quiet_cross hp hq hr hs out rate diff
      (van p r a) (van p s b) (van q r c) (van q s d))
  push Not at both
  exact ⟨both.1, by linarith only [rate,both.1,both.2], by linarith only [rate,both.1,both.2]⟩

/-- With no other occupied diameter the group is exactly this pair,
including both orders. -/
theorem exact_group {u : State} {p q : Lattice} (active : combined u p q ≠ 0)
    (alone : ∀ r s, p+q = r+s →
      length p ^ 2 + length q ^ 2 = length r ^ 2 + length s ^ 2 →
      p ≠ r → p ≠ s → u.val r ≠ 0 → u.val s ≠ 0 → False) :
    grouped u (p+q) (length p ^ 2 + length q ^ 2) = combined u p q := by
  let k := p+q
  let ρ := length p ^ 2 + length q ^ 2
  have ne := (occupied active).2.2
  have two : ({p,q} : Finset Lattice) ⊆ ends k ρ := by
    intro x hx
    rw [mem_ends]
    rcases mem_insert.mp hx with e | h
    · simp [e, k, ρ, incomingDecay, add_comm]
    · simp [mem_singleton.mp h, k, ρ, incomingDecay]
  have only : ∑ x ∈ ({p,q} : Finset Lattice), incoming u k x = grouped u k ρ := by
    apply sum_subset two
    intro x hx notin
    simp only [mem_insert, mem_singleton, not_or] at notin
    have out : p+q = k-x+x := (sub_add_cancel k x).symm
    have no := alone (k-x) x out (mem_ends.mp hx).symm
      (fun h => notin.2 (add_left_cancel (by rw [← h] at out; exact out.symm))) (Ne.symm notin.1)
    rw [incoming_eq]
    by_cases h : u.val (k-x) = 0
    · simp [h]
    · simp [not_not.mp (no h)]
  rw [sum_insert (by simpa using ne), sum_singleton] at only
  exact only.symm.trans (add_comm _ _)

theorem first_unequal {u : State} {p q : Lattice}
    (active : combined u p q ≠ 0) (diff : length p ^ 2 ≠ length q ^ 2)
    (first : ∀ x y, combined u x y ≠ 0 → gap p q ≤ gap x y) :
    grouped u (p+q) (length p ^ 2 + length q ^ 2) = combined u p q :=
  exact_group active fun _ _ out rate pr ps hr hs =>
    diff (same_sphere active first out rate pr ps hr hs).1

/-- The ratio required when the two rows are at heights zero and one. -/
def ratio (d : ℝ) := (d-1)/(d+1)

/-- The very same middle coefficient occurs in two different
cancellations. Those equalities forbid a third cancellation. -/
theorem three_columns {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {x y z : ℂ}
    (hx : x ≠ 0) (left : y = (ratio a : ℂ) * x) (right : z = (ratio b : ℂ) * y) :
    z ≠ (ratio (a+b) : ℂ) * x := by
  have lt : ratio b * ratio a < ratio (a+b) := by
    have pa : 0 < a + 1 := by linarith
    have pb : 0 < b + 1 := by linarith
    have pc : 0 < a + b + 1 := by linarith
    have small : ratio b < 1 := (div_lt_one pb).mpr (by linarith)
    have pos : 0 < ratio a := div_pos (sub_pos.mpr ha) pa
    refine (mul_lt_of_lt_one_left pos small).trans ?_
    exact (div_lt_div_iff₀ pa pc).mpr (by linarith)
  rw [right, left, ← mul_assoc]
  exact fun e => lt.ne (by exact_mod_cast mul_right_cancel₀ hx e)

end
end APulso.Diameters
