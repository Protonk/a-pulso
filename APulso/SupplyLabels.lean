import APulso.SupplyBound
import APulso.ReverseOrders

/-! The component of the eligible inputs left after deleting whole labels
modulo ℤk. The two orders of a pair belong to opposite labels. -/

namespace APulso.SupplyLabels
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot SupplyBound FourierProducts ReturnQuota Finset
open scoped Classical InnerProductSpace
noncomputable section

/-- Sum of the ordered inputs with transported endpoint in S. -/
def total (u : State) (k : Lattice) (S : Set Lattice) : CVec :=
  ∑' q, S.indicator (incoming u k) q

/-- One representative covers its own label and the opposite label. -/
def sameLabel (k a q : Lattice) : Prop :=
  ∃ j : ℤ, q = a + j • k ∨ k-q = a + j • k

def touched (k : Lattice) (R : Finset Lattice) : Set Lattice :=
  {q | ∃ a ∈ R, sameLabel k a q}

theorem swap (k q : Lattice) (R : Finset Lattice) :
    k-q ∈ touched k R ↔ q ∈ touched k R := by
  simp only [touched, Set.mem_ofPred_eq, sameLabel, sub_sub_cancel, or_comm]

theorem label_symm {k a q : Lattice} (h : sameLabel k a q) : sameLabel k q a := by
  obtain ⟨j, eq | eq⟩ := h
  · exact ⟨-j, .inl (by rw [eq, neg_smul]; abel)⟩
  · exact ⟨j, .inr (by rw [← sub_sub_cancel k q, eq]; abel)⟩

/-- Absolute cost before division by the heat rate. The covered part
of each label may be an arbitrary subset. -/
theorem label_cost (u : State) {k : Lattice} (hk : k ≠ 0)
    (D : Set Lattice) (R : Finset Lattice)
    (cover : ∀ q ∈ D, ∃ a ∈ R, ∃ j : ℤ, q = a + j • k) :
    (∑' q, if q ∈ D then ‖incoming u k q‖ else (0 : ℝ)) ^ 2 ≤
      16 * (R.card : ℝ) * inputSquares u k := by
  have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap hk)
  have b := cost_sq u hk D R cover
  rw [ReturnQuota.cost, div_pow, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide, div_mul_eq_mul_div] at b
  exact (div_le_div_iff_of_pos_right (pow_pos pos 4)).mp b

/-- Removing two sets can lose at most the sum of their absolute costs,
including when they overlap. -/
theorem deficit (u : State) (k : Lattice) {e : CVec} (he : ‖e‖ ≤ 1)
    (G D : Set Lattice) :
    along e (bilinear u.val u.val k) ≤
      (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) +
      (∑' q, if q ∈ D then ‖incoming u k q‖ else (0 : ℝ)) +
      along e (total u k (G \ D)) := by
  let P : CVec →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ e).restrictScalars ℝ)
  let a q := ‖incoming u k q‖
  have h (q) : P (incoming u k q) ≤ a q :=
    (Complex.re_le_norm (inner ℂ e (incoming u k q))).trans
      ((norm_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) he))
  have rem := (incoming_sum u k).summable.norm.indicator Gᶜ
  have keep := (incoming_sum u k).summable.indicator (G \ D)
  refine hasSum_le ?_ (P.hasSum (incoming_sum u k))
    ((rem.hasSum.add (series u k D).hasSum).add (P.hasSum keep.hasSum))
  intro q
  change P (incoming u k q) ≤ Gᶜ.indicator a q + (if q ∈ D then a q else 0) +
    P ((G \ D).indicator (incoming u k) q)
  by_cases g : q ∈ G
  · by_cases d : q ∈ D
    · simpa [Set.indicator, g, d] using h q
    · simp [Set.indicator, g, d]
  simp [Set.indicator, g]
  refine (h q).trans (le_add_of_nonneg_right ?_)
  split
  · exact norm_nonneg _
  · exact le_rfl

variable {u : State} {k : Lattice} {e : CVec} {M η : ℝ} {G : Set Lattice}

/-- A component in direction e remains after deleting up to the indicated
number of individual labels, independently of the eligibility test. -/
theorem retained (hk : k ≠ 0) (he : ‖e‖ ≤ 1) (hM : 0 ≤ M) (hη : η < 1)
    (big : M * Real.sqrt (length k * inputSquares u k) < along e (bilinear u.val u.val k))
    (loss : (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) ≤
      η * along e (bilinear u.val u.val k))
    (D : Set Lattice) (R : Finset Lattice)
    (cover : ∀ q ∈ D, ∃ a ∈ R, ∃ j : ℤ, q = a + j • k)
    (few : 16 * (R.card : ℝ) ≤ (1 - η) ^ 2 * M ^ 2 * length k) :
    0 < along e (total u k (G \ D)) := by
  have cap := (label_cost u hk D R cover).trans
    (mul_le_mul_of_nonneg_right few (inputSquares_nn u k))
  have bound : (∑' q, if q ∈ D then ‖incoming u k q‖ else (0 : ℝ)) ≤
      (1 - η) * (M * Real.sqrt (length k * inputSquares u k)) := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_pos.mpr hη).le (mul_nonneg hM (Real.sqrt_nonneg _)))
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (show 0 ≤ length k from norm_nonneg _)
      (inputSquares_nn u k))]
    exact cap.trans_eq (by ring)
  have gap := bound.trans_lt (mul_lt_mul_of_pos_left big (sub_pos.mpr hη))
  linarith only [deficit u k he G D, gap, loss]

/-- Each representative now deletes both opposite labels. -/
theorem opposite (hk : k ≠ 0) (he : ‖e‖ ≤ 1) (hM : 0 ≤ M) (hη : η < 1)
    (big : M * Real.sqrt (length k * inputSquares u k) < along e (bilinear u.val u.val k))
    (loss : (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) ≤
      η * along e (bilinear u.val u.val k))
    (R : Finset Lattice) (few : 32 * (R.card : ℝ) ≤ (1 - η) ^ 2 * M ^ 2 * length k) :
    0 < along e (total u k (G \ touched k R)) := by
  apply retained hk he hM hη big loss _ (R ∪ R.image Neg.neg)
  · intro q hq
    obtain ⟨a, ha, j, eq | eq⟩ := hq
    · exact ⟨a, mem_union_left _ ha, j, eq⟩
    · exact ⟨-a, mem_union_right _ (mem_image_of_mem _ ha), 1-j,
        by rw [sub_smul, one_smul, ← sub_sub_cancel k q, eq]; abel⟩
  · have c : (R ∪ R.image Neg.neg).card ≤ R.card + R.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have h : ((R ∪ R.image Neg.neg).card : ℝ) ≤ R.card + R.card := by exact_mod_cast c
    linarith only [h, few]

/-- Positive total on a symmetric set gives a positive component
after combining the two orders of at least one pair. -/
theorem combined_positive (symm : ∀ q ∈ G, k-q ∈ G)
    (pos : 0 < along e (total u k G)) :
    ∃ q ∈ G, 0 < along e (combined u (k-q) q) := by
  let P : CVec →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ e).restrictScalars ℝ)
  have s := ((incoming_sum u k).summable.indicator G).hasSum
  have both := P.hasSum (s.add ((Equiv.subLeft k).hasSum_iff.mpr s))
  by_contra! bad
  have no : P (total u k G + total u k G) ≤ 0 := by
    refine hasSum_le ?_ both hasSum_zero
    intro q
    change P (G.indicator (incoming u k) q + G.indicator (incoming u k) (k-q)) ≤ 0
    by_cases h : q ∈ G
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (symm q h)]
      have b := bad q h
      rw [combined, sub_add_cancel] at b
      exact b
    have n : k-q ∉ G := fun a => h (sub_sub_cancel k q ▸ symm (k-q) a)
    simp [Set.indicator, h, n]
  rw [map_add] at no
  exact (add_pos pos pos).not_ge no

/-- Deleting both labels preserves symmetry, so positivity survives in
the sum of the two orders for some eligible pair outside the deletion. -/
theorem outside (hk : k ≠ 0) (he : ‖e‖ ≤ 1) (hM : 0 ≤ M) (hη : η < 1)
    (big : M * Real.sqrt (length k * inputSquares u k) < along e (bilinear u.val u.val k))
    (loss : (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) ≤
      η * along e (bilinear u.val u.val k))
    (symm : ∀ q ∈ G, k-q ∈ G)
    (R : Finset Lattice) (few : 32 * (R.card : ℝ) ≤ (1 - η) ^ 2 * M ^ 2 * length k) :
    ∃ q ∈ G \ touched k R, 0 < along e (combined u (k-q) q) :=
  combined_positive (fun q h => ⟨symm q h.1, fun bad => h.2 ((swap k q R).mp bad)⟩)
    (opposite hk he hM hη big loss R few)

theorem eligible_swap (k : Lattice) (P Q : Set Lattice) (q : Lattice)
    (hq : q ∈ eligible k P Q) : k-q ∈ eligible k P Q := by
  simp only [eligible, Set.mem_ofPred_eq, sub_sub_cancel] at *
  tauto

/-- For the symmetric eligibility test one can choose more than L
positive combined pairs with mutually distinct labels up to sign. -/
theorem many (hk : k ≠ 0) (he : ‖e‖ ≤ 1) (hM : 0 ≤ M) (hη : η < 1)
    (big : M * Real.sqrt (length k * inputSquares u k) < along e (bilinear u.val u.val k))
    (loss : (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) ≤
      η * along e (bilinear u.val u.val k))
    (symm : ∀ q ∈ G, k-q ∈ G)
    (L : ℕ) (few : 32 * (L : ℝ) ≤ (1 - η) ^ 2 * M ^ 2 * length k) :
    ∃ S : Finset Lattice, S.card = L + 1 ∧
      (∀ q ∈ S, q ∈ G ∧ 0 < along e (combined u (k-q) q)) ∧
      ∀ a ∈ S, ∀ q ∈ S, sameLabel k a q → a = q := by
  suffices h : ∀ n ≤ L + 1, ∃ S : Finset Lattice, S.card = n ∧
      (∀ q ∈ S, q ∈ G ∧ 0 < along e (combined u (k-q) q)) ∧
      ∀ a ∈ S, ∀ q ∈ S, sameLabel k a q → a = q from h _ le_rfl
  intro n
  induction n with
  | zero => intro; exact ⟨∅, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨S, hS, pos, distinct⟩ := ih (by omega)
    have sz : (S.card : ℝ) ≤ L := Nat.cast_le.mpr (by omega)
    obtain ⟨r, ⟨good, fresh⟩, both⟩ := outside hk he hM hη big loss symm S
      ((mul_le_mul_of_nonneg_left sz (by norm_num : (0 : ℝ) ≤ 32)).trans few)
    have new : r ∉ S := fun h => fresh ⟨r, h, 0, .inl (by simp)⟩
    refine ⟨insert r S, by simp [new, hS], ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | old
      · exact ⟨good, both⟩
      · exact pos _ old
    intro a ha q hq same
    rcases mem_insert.mp ha with rfl | old
    · rcases mem_insert.mp hq with rfl | seen
      · rfl
      · exact (fresh ⟨q, seen, label_symm same⟩).elim
    rcases mem_insert.mp hq with rfl | seen
    · exact (fresh ⟨a, old, same⟩).elim
    · exact distinct _ old _ seen same

end
end APulso.SupplyLabels
