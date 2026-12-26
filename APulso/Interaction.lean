import APulso.Wave

/-! The exact interaction of two real transverse cosine waves. First sum
the two advecting rows, then add the opposite ordering and project. -/

namespace APulso.Wave
open Toromi Toromi.PeriodicStability Toromi.Sobolev Complex
open scoped InnerProductSpace
noncomputable section

private def atRow (k : Lattice) (v : CVec) (l : Lattice) : CVec :=
  if l = k then v else 0

private def oddRows (k : Lattice) (v : CVec) (l : Lattice) : CVec :=
  atRow k v l - atRow (-k) v l

private def tone (x : ℝ) (v : CVec) : CVec := (-I * ((x : ℂ)/2)) • v

private theorem sine_row (p : Mode) (x : ℝ) (k : Lattice) :
    (sine p x).val k = oddRows p.k (tone x p.v) k := by
  unfold oddRows atRow
  by_cases hp : k = p.k
  · rw [hp, if_pos rfl, if_neg p.ne_neg, sub_zero]
    exact rows_pos p _
  by_cases hn : k = -p.k
  · rw [if_neg hp, if_pos hn, hn, zero_sub]
    simp [sine, harmonic, rows_neg, tone]
  rw [if_neg hp, if_neg hn, sub_zero]
  exact rows_off _ _ (by simp [hp, hn])

private theorem cosine_pos (p : Mode) (x : ℝ) {k : Lattice} (h : k = p.k ∨ k = -p.k) :
    (cosine p x).val k = ((x : ℂ)/2) • p.v := by
  rcases h with rfl | rfl
  · exact rows_pos p _
  simp [cosine, harmonic, rows_neg]

private theorem scalar (p q : Mode) (x y : ℝ) :
    (-I * inner ℂ (freq q.k) (((x:ℂ)/2) • p.v)) • (((y:ℂ)/2) • q.v) =
      tone (x*y/2) (dot p q • q.v) := by
  rw [inner_smul_right, dot_eq, smul_smul, tone]
  change _ = _ • ((dot p q : ℂ) • q.v)
  rw [smul_smul]
  congr 1
  push_cast
  ring

private theorem advect_row (p q : Mode) (x y : ℝ) (k l : Lattice)
    (h : l = p.k ∨ l = -p.k) :
    let v := tone (x*y/2) (dot p q • q.v)
    advectTerm (cosine p x).val (cosine q y).val k l =
      atRow (q.k + l) v k - atRow (-q.k + l) v k := by
  intro v
  rw [advectTerm, cosine_pos p x h]
  unfold atRow
  simp only [← sub_eq_iff_eq_add]
  by_cases e : k-l = q.k
  · rw [if_pos e, if_neg (e ▸ q.ne_neg : k-l ≠ -q.k),
      cosine_pos q y (Or.inl e), e, sub_zero]
    exact scalar p q x y
  by_cases f : k-l = -q.k
  · rw [if_neg e, if_pos f, cosine_pos q y (Or.inr f), f, freq_neg,
      inner_neg_left, mul_neg, neg_smul, scalar, zero_sub]
  rw [if_neg e, if_neg f, sub_zero]
  have off : (cosine q y).val (k-l) = 0 := rows_off _ _ (by simp [e, f])
  rw [off, smul_zero]

private theorem ordered (p q : Mode) (x y : ℝ) (k : Lattice) :
    let v := tone (x*y/2) (dot p q • q.v)
    (∑' l, advectTerm (cosine p x).val (cosine q y).val k l) =
      oddRows (q.k + p.k) v k + oddRows (q.k - p.k) v k := by
  intro v
  have off (l : Lattice) (hl : l ∉ ({p.k,-p.k} : Finset Lattice)) :
      advectTerm (cosine p x).val (cosine q y).val k l = 0 := by
    simp [advectTerm, cosine, harmonic, rows_off p _ hl]
  rw [tsum_eq_sum off, Finset.sum_pair p.ne_neg, advect_row p q x y k _ (Or.inl rfl),
    advect_row p q x y k _ (Or.inr rfl)]
  simp only [oddRows, v, sub_eq_add_neg, neg_add, neg_neg]
  abel

private theorem project_add (k : Lattice) (u v : CVec) :
    projection k (u+v) = projection k u + projection k v := by
  simp only [projection, inner_add_right, add_div, add_smul]
  abel

private theorem project_tone (k : Lattice) (x : ℝ) (v : CVec) :
    projection k (tone x v) = tone x (projection k v) := by
  simp only [tone, projection, inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

private theorem project_odd (k l : Lattice) (x : ℝ) (v : CVec) :
    projection l (oddRows k (tone x v) l) = oddRows k (tone x (projection k v)) l := by
  have neg (u : CVec) : projection (-k) u = projection k u := by
    simp [projection, freq_neg, MildState.length_neg, inner_neg_left, neg_div]
  have sub (u v : CVec) : projection l (u-v) = projection l u - projection l v := by
    simp only [projection, inner_sub_right, sub_div, sub_smul]
    abel
  have zero : projection l 0 = 0 := by simp [projection]
  unfold oddRows atRow
  rw [sub]
  congr 1
  · split
    next e => rw [e, project_tone]
    exact zero
  · split
    next e => rw [e, neg, project_tone]
    exact zero

private theorem odd_add (k l : Lattice) (x : ℝ) (u v : CVec) :
    oddRows k (tone x u) l + oddRows k (tone x v) l = oddRows k (tone x (u+v)) l := by
  simp only [oddRows, atRow, tone, smul_add]
  split_ifs <;> abel

private theorem odd_sub (k l : Lattice) (x : ℝ) (u v : CVec) :
    oddRows k (tone x u) l + oddRows (-k) (tone x v) l = oddRows k (tone x (u-v)) l := by
  simp only [oddRows, atRow, neg_neg, tone, smul_sub]
  split_ifs <;> abel

/-- Ordered advections add at the sum frequency and subtract at q − p.
The two real sine waves include pressure projection at their own rows. -/
theorem interaction (p q : Mode) (hp : q.k + p.k ≠ 0) (hm : q.k - p.k ≠ 0) (x y : ℝ) :
    bilinear (cosine p x).val (cosine q y).val +
      bilinear (cosine q y).val (cosine p x).val =
      (sine (high p q hp) (x*y/2)).val + (sine (low p q hm) (x*y/2)).val := by
  funext k
  simp only [Pi.add_apply, bilinear, ordered, sine_row]
  rw [← project_add, add_comm p.k q.k, ← neg_sub q.k p.k, mul_comm y x,
    add_add_add_comm, odd_add, odd_sub, project_add, project_odd, project_odd]
  rfl

end
end APulso.Wave
