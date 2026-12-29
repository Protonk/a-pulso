import APulso.ResidueDigits

/-! Count paths with few levels of more than b^s occupied children.
The count applies to a finite selection from any ambient set of keys.
At each node we measure occupancy in that original set. -/

namespace APulso.ResidueTree
open Toromi.Sobolev Finset
open scoped Classical
noncomputable section

/-- A whole class at depth m has more than b^s occupied children.
Every path through it spends one unit, whichever child it takes. -/
def wide (b s : ℕ) (S : Set Lattice) (p : Lattice) (m : ℕ) : Prop :=
  b^s < (children b m S p).ncard

/-- Bound the number of wide classes on the path of p through every depth. -/
def Sparse (b s D : ℕ) (S : Set Lattice) (p : Lattice) : Prop :=
  ∀ m : ℕ, ((range m).filter (wide b s S p)).card ≤ D

def cost (b s D : ℕ) : ℝ := 2^s * (b : ℝ)^((3-s)*D+s)

variable {b s D : ℕ} {S : Set Lattice} {F : Finset Lattice}

theorem cost_pos (hb : 2 ≤ b) (s D : ℕ) : 0 < cost b s D := by
  have : 0 < b := by omega
  unfold cost
  positivity

private theorem step (f : ℕ → Prop) (i n : ℕ) :
    ((Ico i (i+1+n)).filter f).card =
      ((Ico (i+1) (i+1+n)).filter f).card + if f i then 1 else 0 := by
  have part : Ico i (i+1+n) = insert i (Ico (i+1) (i+1+n)) := by
    ext j
    simp only [mem_insert, mem_Ico]
    omega
  rw [part, filter_insert]
  split <;> simp

private theorem fan (hb : 2 ≤ b) (hs : s ≤ 3) (i : ℕ) (p : Lattice)
    (sub : ∀ q ∈ F, q ∈ S) (same : ∀ q ∈ F, residue b i q = residue b i p) :
    (F.image (residue b (i+1))).card ≤
      b^(s + (3-s) * (if wide b s S p i then 1 else 0)) := by
  have incl : ↑(F.image (residue b (i+1))) ⊆ children b i S p := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    exact ⟨q, ⟨sub q hq, same q hq⟩, rfl⟩
  rw [← Set.ncard_coe_finset]
  apply (Set.ncard_le_ncard incl (children_finite hb i S p)).trans
  split
  · rw [mul_one, Nat.add_sub_of_le hs]
    exact children_bound hb i S p
  · rw [mul_zero, add_zero]
    exact le_of_not_gt (by assumption)

/-- Inside a class at depth i count separated paths down n further levels.
The same residue equality fixes the cost of the first step on every path. -/
private theorem paths (hb : 2 ≤ b) (hs : s ≤ 3) (i n : ℕ) (sub : ∀ p ∈ F, p ∈ S)
    (same : ∀ p ∈ F, ∀ q ∈ F, residue b i p = residue b i q)
    (thin : ∀ p ∈ F, ((Ico i (i+n)).filter (wide b s S p)).card ≤ D)
    (sep : Set.InjOn (residue b (i+n)) ↑F) :
    F.card ≤ b^((3-s)*D+s*n) := by
  induction n generalizing i D F with
  | zero =>
    have one : F.card ≤ 1 := card_le_one.mpr fun p hp q hq => sep hp hq (same p hp q hq)
    exact one.trans (Nat.one_le_pow _ _ (by omega))
  | succ n ih =>
    obtain h | ⟨p,hp⟩ := F.eq_empty_or_nonempty
    · simp [h]
    rw [show i+(n+1) = i+1+n by omega] at thin sep
    let a : ℕ := if wide b s S p i then 1 else 0
    have first (q : Lattice) (hq : q ∈ F) :
        ((Ico (i+1) (i+1+n)).filter (wide b s S q)).card + a ≤ D := by
      have eq : wide b s S q i = wide b s S p i := by
        unfold wide
        rw [children_eq S (same q hq p hp)]
      have h := thin q hq
      rw [step, eq] at h
      exact h
    have ha : a ≤ D := (Nat.le_add_left _ _).trans (first p hp)
    let f := residue b (i+1)
    have rest (t : Lattice) :
        (F.filter fun q => f q = t).card ≤ b^((3-s)*(D-a)+s*n) := by
      apply ih (i+1)
      · exact fun q hq => sub q (mem_filter.mp hq).1
      · exact fun q hq u hu => (mem_filter.mp hq).2.trans (mem_filter.mp hu).2.symm
      · exact fun q hq => Nat.le_sub_of_add_le (first q (mem_filter.mp hq).1)
      · exact sep.mono (by exact_mod_cast filter_subset _ F)
    calc
      F.card = ∑ t ∈ F.image f, (F.filter fun q => f q = t).card := card_eq_sum_card_image f F
      _ ≤ (F.image f).card * b^((3-s)*(D-a)+s*n) := by
        simpa only [sum_const, smul_eq_mul] using
          sum_le_sum (s := F.image f) (fun t _ => rest t)
      _ ≤ b^(s+(3-s)*a) * b^((3-s)*(D-a)+s*n) :=
        Nat.mul_le_mul_right _ (fan hb hs i p sub (fun q hq => same q hq p hp))
      _ = b^((3-s)*(a+(D-a))+s*(n+1)) := by rw [← pow_add]; congr 1; ring
      _ = b^((3-s)*D+s*(n+1)) := by rw [Nat.add_sub_of_le ha]

/-- A finite selection of sparse paths occupies at most b^((3−s)D+sm)
distinct leaves when the depth m residues separate the selection. -/
theorem leaves (hb : 2 ≤ b) (hs : s ≤ 3) (m : ℕ) (sub : ∀ p ∈ F, p ∈ S)
    (thin : ∀ p ∈ F, ((range m).filter (wide b s S p)).card ≤ D)
    (sep : Set.InjOn (residue b m) ↑F) :
    F.card ≤ b^((3-s)*D+s*m) := by
  apply paths hb hs 0 m sub
  · simp only [residue_zero, implies_true]
  · simpa only [zero_add, Nat.Ico_zero_eq_range] using thin
  · simpa only [zero_add] using sep

/-- The first power strictly larger than the diameter suffices. For
s = 2 this costs 4 b^(D+2) r² and for s = 1 it costs 2 b^(2D+1) r. -/
theorem count {r : ℝ} (hb : 2 ≤ b) (hs : s ≤ 3) (sub : ∀ p ∈ F, p ∈ S)
    (thin : ∀ p ∈ F, Sparse b s D S p) (hr : 1 ≤ r)
    (ball : ∀ p ∈ F, length p ≤ r) :
    (F.card : ℝ) ≤ cost b s D * r^s := by
  have big : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2*r by linarith) big
  have sep : Set.InjOn (residue b (m+1)) ↑F := fun p hp q hq h =>
    separate hi (ball p hp) (ball q hq) h
  have c := leaves hb hs (m+1) sub (fun p hp => thin p hp _) sep
  calc
    (F.card : ℝ) ≤ (b : ℝ)^((3-s)*D+s*(m+1)) := by exact_mod_cast c
    _ = (b : ℝ)^((3-s)*D+s) * ((b : ℝ)^m)^s := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ (b : ℝ)^((3-s)*D+s) * (2*r)^s := by gcongr
    _ = cost b s D * r^s := by rw [cost, mul_pow]; ring

end
end APulso.ResidueTree
