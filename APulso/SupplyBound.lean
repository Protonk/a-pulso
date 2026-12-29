import APulso.ReturnMass

/-! The cost of the small sources in the half-derivative energy
estimate and the number of contributing inputs at the other sources. -/

namespace APulso.SupplyBound
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot Finset
open scoped InnerProductSpace Classical
noncomputable section

/-- Any scalar majorant below the cutoff can pay for a heat source.
The zero frequency contributes zero to the homogeneous norm. -/
theorem cheap_bound (u : State) (a : Lattice → ℝ) {M : ℝ}
    (small : ∀ k ≠ 0, |a k| ≤ M * Real.sqrt (length k * inputSquares u k)) :
    Summable (fun k => a k ^ 2 / length k) ∧
    ∑' k, a k ^ 2 / length k ≤ M ^ 2 * (energy u * slopeSize u) := by
  have nn (k) : 0 ≤ a k ^ 2 / length k := div_nonneg (sq_nonneg _) (norm_nonneg _)
  have le (k) : a k ^ 2 / length k ≤ M ^ 2 * inputSquares u k := by
    by_cases e : k = 0
    · rw [e, show length 0 = 0 by simp [length, vector], div_zero]
      exact mul_nonneg (sq_nonneg _) (inputSquares_nn u _)
    have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap e)
    have h := pow_le_pow_left₀ (abs_nonneg _) (small k e) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg pos.le (inputSquares_nn u k))] at h
    exact (div_le_iff₀ pos).mpr (h.trans_eq (by ring))
  have hs := (inputSquares_sum u).mul_left (M ^ 2)
  have s := Summable.of_nonneg_of_le nn le hs.summable
  exact ⟨s, (s.tsum_le_tsum le hs.summable).trans_eq hs.tsum_eq⟩

/-- The mask can depend on the full state. No symmetry of the mask is required. -/
theorem cheap_rows (u : State) (S : Set Lattice) {M : ℝ} (hM : 0 ≤ M)
    (small : ∀ k ∈ S, k ≠ 0 →
      ‖bilinear u.val u.val k‖ ≤ M * Real.sqrt (length k * inputSquares u k)) :
    Summable (fun k => ‖S.indicator (bilinear u.val u.val) k‖ ^ 2 / length k) ∧
    ∑' k, ‖S.indicator (bilinear u.val u.val) k‖ ^ 2 / length k ≤
      M ^ 2 * (energy u * slopeSize u) := by
  apply cheap_bound u (fun k => ‖S.indicator (bilinear u.val u.val) k‖)
  intro k hk
  rw [abs_norm]
  by_cases h : k ∈ S
  · rw [Set.indicator_of_mem h]
    exact small k h hk
  rw [Set.indicator_of_notMem h, norm_zero]
  exact mul_nonneg hM (Real.sqrt_nonneg _)

/-- A directional test can use either the direction of the source itself
or a receiving row at a later date. -/
def along (e z : CVec) : ℝ := (inner ℂ e z).re

/-- If the excluded inputs have small total length and all remaining
positive contributions lie on the list, the list pays for the deficit. -/
theorem deficit (u : State) (k : Lattice) {e : CVec} (he : ‖e‖ ≤ 1)
    (G : Set Lattice) (S : Finset Lattice)
    (cover : ∀ q ∈ G, q ∉ S → along e (incoming u k q) ≤ 0) :
    along e (bilinear u.val u.val k) ≤
      (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) +
      ∑ q ∈ S, ‖incoming u k q‖ := by
  let P : CVec →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ e).restrictScalars ℝ)
  let a q := ‖incoming u k q‖
  have h (q) : P (incoming u k q) ≤ a q :=
    (Complex.re_le_norm (inner ℂ e (incoming u k q))).trans
      ((norm_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) he))
  have rem : Summable (Gᶜ.indicator a) := (incoming_sum u k).summable.norm.indicator _
  have mask : HasSum (fun q => if q ∈ S then a q else 0) (∑ q ∈ S, a q) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := S) (fun q _ => hasSum_ite_eq q (a q))
  refine hasSum_le ?_ (P.hasSum (incoming_sum u k)) (rem.hasSum.add mask)
  intro q
  change P (incoming u k q) ≤ Gᶜ.indicator a q + (if q ∈ S then a q else 0)
  by_cases good : q ∈ G
  · rw [Set.indicator_of_notMem (show q ∉ Gᶜ from fun ng => ng good), zero_add]
    split
    · exact h q
    · exact cover q good ‹_›
  rw [Set.indicator_of_mem (show q ∈ Gᶜ from good)]
  refine (h q).trans (le_add_of_nonneg_right ?_)
  split
  · exact norm_nonneg _
  · exact le_rfl

/-- At an expensive output a positive ordered contribution remains in G
after deleting any list of the indicated size. G can be chosen afresh
at each date. The count concerns ordered splits, with q transported. -/
theorem more (u : State) (k : Lattice) {e : CVec} (he : ‖e‖ ≤ 1)
    (G : Set Lattice) {M η : ℝ} (hM : 0 ≤ M) (hη : η < 1)
    (big : M * Real.sqrt (length k * inputSquares u k) < along e (bilinear u.val u.val k))
    (loss : (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) ≤
      η * along e (bilinear u.val u.val k))
    (S : Finset Lattice) (few : (S.card : ℝ) ≤ (1 - η) ^ 2 * M ^ 2 * length k) :
    ∃ q ∈ G, q ∉ S ∧ 0 < along e (incoming u k q) := by
  by_contra! no
  have d := deficit u k he G S no
  have h := mul_lt_mul_of_pos_left big (sub_pos.mpr hη)
  have lt : (1 - η) * (M * Real.sqrt (length k * inputSquares u k)) <
      ∑ q ∈ S, ‖incoming u k q‖ := by linarith only [d, h, loss]
  have sq := pow_lt_pow_left₀ lt
    (mul_nonneg (sub_pos.mpr hη).le (mul_nonneg hM (Real.sqrt_nonneg _))) (by decide : 2 ≠ 0)
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (show 0 ≤ length k from norm_nonneg _)
    (inputSquares_nn u k))] at sq
  have ub := (incoming_list u k S).trans
    (mul_le_mul_of_nonneg_right few (inputSquares_nn u k))
  exact sq.not_ge (ub.trans_eq (by ring))

/-- A split is eligible when both parents already belong to P or at least
one belongs to Q. No nesting of P and Q is assumed. -/
def eligible (k : Lattice) (P Q : Set Lattice) : Set Lattice :=
  {q | (q ∈ P ∧ k-q ∈ P) ∨ q ∈ Q ∨ k-q ∈ Q}

def missing (u : State) (P : Set Lattice) (q : Lattice) : ℝ :=
  if q ∈ P then 0 else ‖u.val q‖

/-- Each excluded split has a parent outside P and the opposite
parent outside Q. The two possible assignments cost one convolution each. -/
theorem uncovered (u : State) (k : Lattice) (P Q : Set Lattice) :
    (∑' q, (eligible k P Q)ᶜ.indicator (fun r => ‖incoming u k r‖) q) ≤
      2 * length k * ∑' q, missing u P q * missing u Q (k-q) := by
  let a q := missing u P q * missing u Q (k-q)
  let b q := ‖u.val q‖ ^ 2
  have n (R : Set Lattice) (q : Lattice) : 0 ≤ missing u R q := by
    unfold missing
    split <;> simp
  have l (R : Set Lattice) (q : Lattice) : missing u R q ≤ ‖u.val q‖ := by
    unfold missing
    split <;> simp
  have sb : Summable b := by simpa [b, profile] using (squares u 0 (by decide)).summable
  have rev : Summable (fun q => b (k-q)) := (Equiv.subLeft k).summable_iff.mpr sb
  have sa : Summable a := by
    apply Summable.of_nonneg_of_le (f := fun q => b q + b (k-q))
      (fun q => mul_nonneg (n P q) (n Q (k-q))) _ (sb.add rev)
    intro q
    refine (mul_le_mul (l P q) (l Q (k-q)) (n Q _) (norm_nonneg _)).trans ?_
    unfold b
    nlinarith [sq_nonneg (‖u.val q‖ - ‖u.val (k-q)‖)]
  have ms := (incoming_sum u k).summable.norm.indicator ((eligible k P Q)ᶜ)
  have right := (sa.hasSum.add ((Equiv.subLeft k).hasSum_iff.mpr sa.hasSum)).mul_left (length k)
  refine le_trans (hasSum_le ?_ ms.hasSum right) ?_
  · intro q
    change (eligible k P Q)ᶜ.indicator (fun r => ‖incoming u k r‖) q ≤
      length k * (a q + a (k-q))
    have nn (r) : 0 ≤ a r := mul_nonneg (n P _) (n Q _)
    have nk : 0 ≤ length k := norm_nonneg _
    by_cases good : q ∈ eligible k P Q
    · rw [Set.indicator_of_notMem (show q ∉ (eligible k P Q)ᶜ from fun ng => ng good)]
      exact mul_nonneg nk (add_nonneg (nn _) (nn _))
    rw [Set.indicator_of_mem (show q ∈ (eligible k P Q)ᶜ from good)]
    refine (ReturnQuota.at_output u k q).trans (mul_le_mul_of_nonneg_left ?_ nk)
    change ¬ ((q ∈ P ∧ k-q ∈ P) ∨ q ∈ Q ∨ k-q ∈ Q) at good
    have nq : q ∉ Q := fun h => good (.inr (.inl h))
    have nr : k-q ∉ Q := fun h => good (.inr (.inr h))
    by_cases hp : q ∈ P
    · have hr : k-q ∉ P := fun h => good (.inl ⟨hp, h⟩)
      exact (show _ = a (k-q) by simp [a, missing, hr, nq, mul_comm]).trans_le
        (le_add_of_nonneg_left (nn _))
    · exact (show _ = a q by simp [a, missing, hp, nr]).trans_le
        (le_add_of_nonneg_right (nn _))
  · change length k * ((∑' q, a q) + ∑' q, a q) ≤ 2 * length k * ∑' q, a q
    exact le_of_eq (by ring)


/-- At any event failing either strict test the source is bounded
by a cheap term plus the convolution of two residual amplitudes.
The scalar b may depend on the direction at the receiving time. -/
theorem rejected (u : State) (k : Lattice) (P Q : Set Lattice) {M η b : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η)
    (fail : ¬ (M * Real.sqrt (length k * inputSquares u k) < b ∧
      (∑' q, (eligible k P Q)ᶜ.indicator (fun r => ‖incoming u k r‖) q) < η * b)) :
    b ≤ M * Real.sqrt (length k * inputSquares u k) +
      2 / η * length k * ∑' q, missing u P q * missing u Q (k-q) := by
  have cheap := mul_nonneg hM (Real.sqrt_nonneg (length k * inputSquares u k))
  have price : 0 ≤ 2 / η * length k * ∑' q, missing u P q * missing u Q (k-q) := by
    refine mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (tsum_nonneg ?_)
    intro q
    unfold missing
    split <;> split <;> simp [mul_nonneg]
  rcases le_or_gt b (M * Real.sqrt (length k * inputSquares u k)) with small | large
  · exact small.trans (le_add_of_nonneg_right price)
  have bad := (le_of_not_gt fun h => fail ⟨large, h⟩).trans (uncovered u k P Q)
  apply le_trans _ (le_add_of_nonneg_left cheap)
  apply (mul_le_mul_iff_right₀ hη).mp
  exact bad.trans_eq (by field_simp)

/-- A finite family of positive witnesses can be chosen without
reusing an unordered pair. Each witness specifies a positive order. -/
theorem many (u : State) (k : Lattice) {e : CVec} (he : ‖e‖ ≤ 1)
    (G : Set Lattice) {M η : ℝ} (hM : 0 ≤ M) (hη : η < 1)
    (big : M * Real.sqrt (length k * inputSquares u k) < along e (bilinear u.val u.val k))
    (loss : (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) ≤
      η * along e (bilinear u.val u.val k))
    (N : ℕ) (few : 2 * (N : ℝ) ≤ (1 - η) ^ 2 * M ^ 2 * length k) :
    ∃ S : Finset Lattice, S.card = N + 1 ∧
      ∀ q ∈ S, q ∈ G ∧ 0 < along e (incoming u k q) ∧ k-q ∉ S := by
  suffices h : ∀ n ≤ N + 1, ∃ S : Finset Lattice, S.card = n ∧
      ∀ q ∈ S, q ∈ G ∧ 0 < along e (incoming u k q) ∧ k-q ∉ S from h _ le_rfl
  intro n
  induction n with
  | zero => intro; exact ⟨∅, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨S, hS, hs⟩ := ih (by omega)
    let T := S ∪ S.image (Equiv.subLeft k)
    have card : T.card ≤ 2 * N :=
      (card_union_le _ _).trans (by rw [card_image_of_injective _ (Equiv.subLeft k).injective]; omega)
    obtain ⟨r, good, out, pos⟩ := more u k he G hM hη big loss T
      (le_trans (by exact_mod_cast card : (T.card : ℝ) ≤ 2 * N) few)
    have fresh : r ∉ S := fun hr => out (mem_union_left _ hr)
    have opp : k-r ∉ S := fun hr => out (mem_union_right _ (mem_image.mpr
      ⟨k-r, hr, by simp⟩))
    have off : k-r ≠ r := by
      intro hr
      simp [along, incoming, advectTerm, hr, u.property.1.2.2, projection] at pos
    refine ⟨insert r S, by simp [fresh, hS], ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | old
    · exact ⟨good, pos, by simp [off, opp]⟩
    obtain ⟨ok, hit, miss⟩ := hs q old
    refine ⟨ok, hit, fun ho => ?_⟩
    rcases mem_insert.mp ho with eq | eq
    · exact out (mem_union_right _ (mem_image.mpr ⟨q, old, eq⟩))
    · exact miss eq

end
end APulso.SupplyBound
