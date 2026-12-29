import APulso.SquareWeights

/-! Count distinct shorter inputs at one output. Count the two orders
of a split separately only when returning to the actual mask. The
inverse square of the longer length pays for the entire tail. -/

namespace APulso.ResidueSource
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime RelayOrders SquarePacking Finset
open scoped Classical
noncomputable section

variable {Q : Lattice → Set Lattice} {w : Lattice → ℝ} {k : Lattice}
  {C m R r : ℝ} {P : Finset Lattice}

/-- At each output count *distinct* shorter inputs through radius r.
On a tie the transported key is used for this order. -/
def Linear (Q : Lattice → Set Lattice) (C : ℝ) : Prop :=
  ∀ k (r : ℝ), 1 ≤ r → ∀ P : Finset Lattice,
    (∀ p ∈ P, length p ≤ r ∧ ∃ q ∈ Q k, short (k,q) = p) → (P.card : ℝ) ≤ C*r

def Quadratic (Q : Lattice → Set Lattice) (C : ℝ) : Prop :=
  ∀ k (r : ℝ), 1 ≤ r → ∀ P : Finset Lattice,
    (∀ p ∈ P, length p ≤ r ∧ ∃ q ∈ Q k, short (k,q) = p) → (P.card : ℝ) ≤ C*r^2

/-- Use w = 1 for a linear count and w = max(1,|p|) for a quadratic count. -/
def Weighted (Q : Lattice → Set Lattice) (w : Lattice → ℝ) (C : ℝ) : Prop :=
  ∀ k (r : ℝ), 1 ≤ r → ∀ P : Finset Lattice,
    (∀ p ∈ P, length p ≤ r ∧ ∃ q ∈ Q k, short (k,q) = p) → (∑ p ∈ P, (w p)⁻¹) ≤ C*r

theorem Linear.weighted (h : Linear Q C) : Weighted Q (fun _ => 1) C := by
  intro k r hr P cover
  simpa using h k r hr P cover

private theorem raise (hc : 0 ≤ C) (hR : 0 < R) (hr : R ≤ r) (hm : m ≤ C*R) :
    2*C/r - m/r^2 ≤ 2*C/R - m/R^2 := by
  have rp := hR.trans_le hr
  have nn : 0 ≤ 2*C*R*r - m*(r+R) := by
    have le := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ r+R)
    linarith only [le, mul_nonneg (mul_nonneg hc hR.le) (sub_nonneg.mpr hr)]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hr) nn]

/-- m records the weight already removed. At each step advance R to
the next occupied radius, charging the full weight there only once. -/
private theorem tail (f z : Lattice → ℝ) (hc : 0 ≤ C) (hR : 0 < R)
    (lo : ∀ p ∈ P, R ≤ f p)
    (cap : ∀ t, R ≤ t → ∀ A ⊆ P, (∀ p ∈ A, f p ≤ t) → m + ∑ p ∈ A, z p ≤ C*t) :
    (∑ p ∈ P, z p / (f p)^2) ≤ 2*C/R - m/R^2 := by
  induction P using Finset.strongInductionOn generalizing m R with
  | _ P ih =>
    have hm : m ≤ C*R := by simpa using cap R le_rfl ∅ (empty_subset _) (by simp)
    rcases P.eq_empty_or_nonempty with rfl | ne
    · rw [sum_empty]
      field_simp
      linarith [mul_nonneg hc hR.le]
    obtain ⟨p,hp,least⟩ := P.exists_min_image f ne
    have le := lo p hp
    have next := ih (P.erase p) (erase_ssubset hp) (m := m + z p) (R := f p)
      (hR.trans_le le) (fun j hj => least j (mem_of_mem_erase hj)) (by
        intro t ht A sub b
        have fresh : p ∉ A := fun h => (notMem_erase p P) (sub h)
        have subset : A ⊆ P := sub.trans (erase_subset p P)
        have pay := cap t (le.trans ht) (insert p A) (insert_subset hp subset) (by
          intro j hj
          rcases mem_insert.mp hj with rfl|ha
          · exact ht
          exact b j ha)
        rw [sum_insert fresh, ← add_assoc] at pay
        exact pay)
    rw [← add_sum_erase _ _ hp]
    refine le_trans ?_ (raise hc hR le hm)
    linarith only [next, add_div m (z p) (f p ^ 2)]

/-- The longer input has length at least half the output's length.
The weighted cap for shorter inputs therefore controls the tail at
each output, even when the inverse first powers would diverge. -/
theorem Weighted.distinct (h : Weighted Q w C) (hc : 0 ≤ C) (hk : k ≠ 0)
    (cover : ∀ p ∈ P, ∃ q ∈ Q k, short (k,q) = p) :
    (∑ p ∈ P, (w p)⁻¹ / length (k-p)^2) ≤ 4*C / length k := by
  let R := max 1 (length k / 2)
  have hp := zero_lt_one.trans_le (frequency_gap hk)
  have rp : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  have le (p : Lattice) (hs : p ∈ P) :
      R ≤ length (k-p) ∧ length p ≤ length (k-p) := by
    obtain ⟨q,_,rfl⟩ := cover p hs
    have lo : length k ≤ 2 * length (other (k,q)) :=
      (le_max_left ..).trans (SquareWeights.longest_le_other (k,q))
    have nz : other (k,q) ≠ 0 := by
      intro zero
      rw [zero, show length 0 = 0 by simp [length, vector]] at lo
      linarith
    exact ⟨max_le (frequency_gap nz) ((div_le_iff₀' zero_lt_two).mpr lo), short_le _⟩
  refine (tail (m := 0) (P := P) (fun p => length (k-p)) (fun p => (w p)⁻¹)
    hc rp (fun p hs => (le p hs).1) ?_).trans ?_
  · intro t ht A sub bound
    rw [zero_add]
    exact h k t ((le_max_left ..).trans ht) A
      (fun p ha => ⟨(le p (sub ha)).2.trans (bound p ha), cover p (sub ha)⟩)
  rw [zero_div,sub_zero,div_le_div_iff₀ rp hp]
  have low : length k / 2 ≤ R := le_max_right ..
  linarith only [mul_le_mul_of_nonneg_left low hc]

/-- At fixed output each shorter key p can occur in at most the two
orders with transported key p or k−p. -/
theorem Weighted.orders (h : Weighted Q w C) (hc : 0 ≤ C)
    (hw : ∀ p, 0 < w p) (hk : k ≠ 0) (F : Finset Lattice) (sub : ∀ q ∈ F, q ∈ Q k) :
    (∑ q ∈ F, (w (short (k,q)))⁻¹ / length (other (k,q))^2) ≤ 8*C / length k := by
  let f (q : Lattice) := short (k,q)
  let P := F.image f
  have cap := h.distinct (P := P) hc hk (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ⟨q,sub q hq,rfl⟩)
  rw [← sum_fiberwise_of_maps_to (g := f) (t := P) (fun q hq => mem_image_of_mem f hq)]
  refine le_trans (b := 2 * ∑ p ∈ P, (w p)⁻¹ / length (k-p)^2) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro p _
    have small : (F.filter (f · = p)).card ≤ 2 := by
      have inside : F.filter (f · = p) ⊆ {p,k-p} := by
        intro q hq
        have eq : short (k,q) = p := (mem_filter.mp hq).2
        rcases short_cases (k,q) with a|a
        · exact mem_insert.mpr (Or.inl (a.1.symm.trans eq))
        have h' : k-q = p := a.1.symm.trans eq
        simp [← h']
      exact (card_le_card inside).trans ((card_insert_le ..).trans (by simp))
    have cost := sum_le_card_nsmul (F.filter (f · = p))
      (fun q => (w (short (k,q)))⁻¹ / length (other (k,q))^2)
      ((w p)⁻¹ / length (k-p)^2) (fun q hq => by
        have eq : short (k,q) = p := (mem_filter.mp hq).2
        simp [other,eq])
    rw [nsmul_eq_mul] at cost
    exact cost.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small)
      (div_nonneg (inv_nonneg.mpr (hw p).le) (sq_nonneg _)))
  exact (mul_le_mul_of_nonneg_left cap zero_le_two).trans_eq (by ring)

end
end APulso.ResidueSource
