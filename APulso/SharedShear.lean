import APulso.ShearRows
import APulso.RateClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Data.ZMod.Basic

/-! A single horizontal shear supplies the same ordered transfers at
many outputs of a globally regular launch. Count the transfers lost
to arbitrary lists of heat rates and opposite translation phases. -/

namespace APulso.SharedShear
open Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Toromi.Lifetime
open Interference Brocot FourierProducts Diameters Finset
open scoped Classical
noncomputable section

/-- Horizontal indices, with the zero mode omitted. -/
def band (m : ℕ) : Finset ℤ := (Icc (-(m : ℤ)) m).erase 0

theorem mem_band {m : ℕ} {j : ℤ} : j ∈ band m ↔ j ≠ 0 ∧ |j| ≤ (m : ℤ) := by
  simp [band, abs_le]

theorem band_card (m : ℕ) : (band m).card = 2*m := by
  rw [band, card_erase_of_mem (by simp), Int.card_Icc]
  omega

/-- Each horizontal coefficient is ε. The vertical band extends m
places beyond the output window in both directions. -/
def launch (m N : ℕ) (ε : ℝ) : Launch where
  A := band m
  C := Icc (-((m+N : ℕ) : ℤ)) ((m+N : ℕ) : ℤ)
  a j := if j ∈ band m then ε else 0
  c l := if |l| ≤ ((m+N : ℕ) : ℤ) then ε else 0
  a0 := by simp [mem_band]
  real j := by simp [mem_band, apply_ite (star : ℂ → ℂ)]
  shear j hj := if_neg hj
  vertical l hl := if_neg (by simpa only [abs_le, mem_Icc] using hl)

theorem global (m N : ℕ) (ε : ℝ) : 0 < observable (launch m N ε).state :=
  (launch m N ε).global

def pulse (ε : ℝ) : CVec := Z (-Complex.I * (ε : ℂ)^2)

def slot (n j : ℤ) : Lattice := V (n-j)

theorem slot_injective (n : ℤ) : Function.Injective (slot n) := by
  intro j l h
  simpa [slot, V] using h

theorem split (n j : ℤ) : H j + slot n j = V n := by simp [slot, H, V]

variable {m N Q : ℕ} {n j l : ℤ}

theorem aligned (ε : ℝ) (hn : |n| ≤ (N : ℤ)) (hj : j ∈ band m) :
    incoming (launch m N ε).state (V n) (slot n j) = pulse ε := by
  have within : |n-j| ≤ ((m+N : ℕ) : ℤ) := by
    have a := abs_le.mp (mem_band.mp hj).2
    have b := abs_le.mp hn
    rw [abs_le]
    omega
  rw [slot, Launch.term_at, Launch.term, sub_sub_cancel]
  simp only [launch, if_pos hj, if_pos within, pulse, sq, mul_assoc]

theorem outside (m N : ℕ) (ε : ℝ) (n : ℤ) (q : Lattice)
    (off : q ∉ (band m).image (slot n)) :
    incoming (launch m N ε).state (V n) q = 0 := by
  by_cases h : q ∈ (launch m N ε).C.image V
  · obtain ⟨l,_,rfl⟩ := mem_image.mp h
    have miss : n-l ∉ band m :=
      fun hl => off (mem_image.mpr ⟨n-l, hl, by simp [slot]⟩)
    rw [Launch.term_at, Launch.term]
    simp [launch, miss]
  exact (launch m N ε).incoming_outside n q h

theorem combined_aligned (ε : ℝ) (hn : |n| ≤ (N : ℤ)) (hj : j ∈ band m) :
    combined (launch m N ε).state (H j) (slot n j) = pulse ε := by
  rw [combined, split, aligned ε hn hj, outside, add_zero]
  simp [slot, V, H]

theorem subsum (ε : ℝ) (hn : |n| ≤ (N : ℤ)) {S : Finset ℤ} (sub : S ⊆ band m) :
    (∑ j ∈ S, incoming (launch m N ε).state (V n) (slot n j)) = S.card • pulse ε :=
  (sum_congr rfl (fun _ hj => aligned ε hn (sub hj))).trans (sum_const _)

theorem output (m : ℕ) (ε : ℝ) (hn : |n| ≤ (N : ℤ)) :
    bilinear (launch m N ε).state.val (launch m N ε).state.val (V n) = (2*m) • pulse ε := by
  rw [← (incoming_sum _ _).tsum_eq, tsum_eq_sum (outside m N ε n),
    sum_image (slot_injective n).injOn, subsum ε hn (Subset.refl _), band_card]

theorem size (a : ℕ) (ε : ℝ) : ‖a • pulse ε‖ = a * ε^2 := by
  have unit : ‖pulse ε‖ = ε^2 := by
    unfold pulse
    apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
    rw [Z_norm, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, unit, Real.norm_of_nonneg (Nat.cast_nonneg _)]

/-- A rate determines a horizontal index up to j ↦ n−j. -/
theorem rate_eq (n j l : ℤ) :
    incomingDecay (V n) (slot n j) = incomingDecay (V n) (slot n l) ↔
      j = l ∨ j+l = n := by
  have eq (a : ℤ) : incomingDecay (V n) (slot n a) =
      (a : ℝ)^2 + (1 + ((n : ℝ)-a)^2) := by
    rw [incomingDecay, show V n - slot n a = H a from sub_eq_of_eq_add (split n a).symm,
      H_sq, slot, V_sq, Int.cast_sub]
  rw [eq, eq, ← sub_eq_zero]
  rw [show (j : ℝ)^2 + (1 + ((n : ℝ)-j)^2) - ((l : ℝ)^2 + (1 + ((n : ℝ)-l)^2)) =
    2 * ((j : ℝ)-l) * ((j : ℝ)+l-n) by ring]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
  exact_mod_cast Iff.rfl

def atRate (m : ℕ) (n : ℤ) (r : ℝ) : Finset ℤ :=
  (band m).filter fun j => incomingDecay (V n) (slot n j) = r

theorem rate_card (m : ℕ) (n : ℤ) (r : ℝ) : (atRate m n r).card ≤ 2 := by
  rcases (atRate m n r).eq_empty_or_nonempty with e | ⟨j,hj⟩
  · simp [e]
  refine (card_le_card (show atRate m n r ⊆ {j,n-j} from ?_)).trans card_le_two
  intro l hl
  have h := (rate_eq n l j).mp ((mem_filter.mp hl).2.trans (mem_filter.mp hj).2.symm)
  simp only [mem_insert, mem_singleton]
  omega

theorem grouped_eq (m : ℕ) (ε : ℝ) (hn : |n| ≤ (N : ℤ)) (r : ℝ) :
    grouped (launch m N ε).state (V n) r = (atRate m n r).card • pulse ε := by
  have incl : (atRate m n r).image (slot n) ⊆ ends (V n) r := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact mem_ends.mpr (mem_filter.mp hj).2
  unfold grouped
  rw [← sum_subset incl, sum_image (slot_injective n).injOn]
  · exact subsum ε hn (filter_subset _ _)
  · intro q hq off
    apply outside
    rintro hit
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
    exact off (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,mem_ends.mp hq⟩,rfl⟩)

theorem grouped_bound (m : ℕ) (ε : ℝ) (hn : |n| ≤ (N : ℤ)) (r : ℝ) :
    ‖grouped (launch m N ε).state (V n) r‖ ≤ 2 * ε^2 := by
  rw [grouped_eq m ε hn, size]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast rate_card m n r) (sq_nonneg _)

/-- Residue for the translation by 2π(−n,1,0)/Q. -/
def phase (n : ℤ) (Q : ℕ) (q : Lattice) : ZMod Q := ↑(q.2.1 - n*q.1)

theorem phases (n j : ℤ) (Q : ℕ) :
    phase n Q (V n) = 0 ∧ phase n Q (H j) = j ∧ phase n Q (slot n j) = -j := by
  simp [phase, slot, V, H]

theorem separated (hQ : 2*m < Q) (hj : |j| ≤ (m : ℤ)) (hl : |l| ≤ (m : ℤ)) :
    (j : ZMod Q) = l ↔ j = l := by
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  by_contra ne
  have big := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) ((dvd_abs ..).mpr h)
  have small : |j-l| < (Q : ℤ) := by
    rw [abs_lt]
    rw [abs_le] at hj hl
    omega
  exact small.not_ge big

theorem nontrivial (hQ : 2*m < Q) (hj : j ∈ band m) : (j : ZMod Q) ≠ 0 := by
  obtain ⟨ne,le⟩ := mem_band.mp hj
  simpa using mt (separated hQ le (l := 0) (by simp)).mp ne

/-- The two signs of a horizontal index form exactly one pair of
opposite phases, and the positive indices distinguish these pairs. -/
theorem phase_pair (hQ : 2*m < Q) (hj : j ∈ band m) (hl : l ∈ band m) :
    (j : ZMod Q) = l ∨ (j : ZMod Q) = -l ↔ |j| = |l| := by
  have a := (mem_band.mp hj).2
  have b := (mem_band.mp hl).2
  rw [← Int.cast_neg, separated hQ a b, separated hQ a (by rwa [abs_neg]), abs_eq_abs]

theorem label_count (m : ℕ) : ((band m).image (fun j => |j|)).card = m := by
  have h : (band m).image (fun j => |j|) = Icc 1 (m : ℤ) := by
    ext i
    simp only [mem_image, mem_band, mem_Icc]
    constructor
    · rintro ⟨j,⟨ne,le⟩,rfl⟩
      exact ⟨Int.one_le_abs ne,le⟩
    · rintro ⟨lo,hi⟩
      have e := abs_of_pos (show 0 < i by omega)
      exact ⟨i,⟨by omega, e.le.trans hi⟩,e⟩
  rw [h, Int.card_Icc]
  omega

private def hits (m : ℕ) (z : ZMod Q) := (band m).filter fun j : ℤ => (j : ZMod Q) = z

private theorem one_hit (hQ : 2*m < Q) (z : ZMod Q) : (hits m z).card ≤ 1 := by
  rw [card_le_one]
  intro j hj l hl
  obtain ⟨a,b⟩ := mem_filter.mp hj
  obtain ⟨c,d⟩ := mem_filter.mp hl
  exact (separated hQ (mem_band.mp a).2 (mem_band.mp c).2).mp (b.trans d.symm)

private theorem count_union {α : Type*} (T : Finset α) (f : α → Finset ℤ)
    (cap : ∀ a, (f a).card ≤ 2) : (T.biUnion f).card ≤ 2*T.card := by
  refine card_biUnion_le.trans ((sum_le_sum fun a _ => cap a).trans_eq ?_)
  simp [mul_comm]

/-- Any portions of the chosen phase pairs and rates may be deleted.
There is no charge for the trivial multiplier. -/
theorem deletion_count (hQ : 2*m < Q) (n : ℤ) (L : Finset (ZMod Q)) (R : Finset ℝ)
    {S : Finset ℤ} (sub : S ⊆ band m)
    (cover : ∀ j ∈ S, (j : ZMod Q) = 0 ∨ (j : ZMod Q) ∈ L ∨
      -(j : ZMod Q) ∈ L ∨ incomingDecay (V n) (slot n j) ∈ R) :
    S.card ≤ 2*(L.card + R.card) := by
  let f (z : ZMod Q) := hits m z ∪ hits m (-z)
  have cap (z : ZMod Q) : (f z).card ≤ 2 :=
    (card_union_le ..).trans (add_le_add (one_hit hQ z) (one_hit hQ (-z)))
  have incl : S ⊆ L.biUnion f ∪ R.biUnion (atRate m n) := by
    intro j hj
    have h := sub hj
    rw [mem_union, mem_biUnion, mem_biUnion]
    rcases cover j hj with zero | pos | neg | rate
    · exact (nontrivial hQ h zero).elim
    · exact Or.inl ⟨_,pos,mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,rfl⟩))⟩
    · exact Or.inl ⟨_,neg,mem_union.mpr (Or.inr (mem_filter.mpr ⟨h,(neg_neg _).symm⟩))⟩
    · exact Or.inr ⟨_,rate,mem_filter.mpr ⟨h,rfl⟩⟩
  rw [mul_add]
  exact (card_le_card incl).trans ((card_union_le ..).trans
    (add_le_add (count_union L f cap) (count_union R _ (rate_card m n))))

/-- Compare the deleted vector to the actual unmodified output. A
single finite launch works simultaneously for every |n| ≤ N. -/
theorem robust {ε η : ℝ} (he : ε ≠ 0) (hn : |n| ≤ (N : ℤ)) (hQ : 2*m < Q)
    (L : Finset (ZMod Q)) (R : Finset ℝ) (few : (L.card : ℝ) + R.card < η*m)
    (D : Set Lattice)
    (cover : ∀ q ∈ D, phase n Q q = 0 ∨ phase n Q q ∈ L ∨
      -phase n Q q ∈ L ∨ incomingDecay (V n) q ∈ R) :
    ‖∑' q, if q ∈ D then incoming (launch m N ε).state (V n) q else 0‖ <
      η * ‖bilinear (launch m N ε).state.val (launch m N ε).state.val (V n)‖ := by
  let S := (band m).filter fun j => slot n j ∈ D
  have sub : S ⊆ band m := filter_subset _ _
  have bound : S.card ≤ 2*(L.card + R.card) := by
    apply deletion_count hQ n L R sub
    intro j hj
    have h := cover _ (mem_filter.mp hj).2
    rw [(phases n j Q).2.2, neg_neg, neg_eq_zero] at h
    tauto
  have eq : (∑' q, if q ∈ D then incoming (launch m N ε).state (V n) q else 0) =
      S.card • pulse ε := by
    rw [tsum_eq_sum (s := (band m).image (slot n)) (fun q hq => by
      simp [outside m N ε n q hq]), sum_image (slot_injective n).injOn, ← sum_filter]
    exact subsum ε hn sub
  rw [eq, output m ε hn, size, size, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (sq_pos_of_ne_zero he)
  have b : (S.card : ℝ) ≤ 2*((L.card : ℝ) + R.card) := by exact_mod_cast bound
  push_cast
  linarith only [b,few]

/-! ### A restriction on every shear launch -/

private def invSq (j : ℤ) : ℝ := ((j : ℝ)⁻¹)^2

private theorem interval (M : ℕ) :
    (∑ j ∈ Icc (-(M : ℤ)) M, invSq j) ≤ 4 - 4 / ((M : ℝ)+1) := by
  induction M with
  | zero => norm_num [invSq]
  | succ M ih =>
    rw [Nat.cast_succ (R := ℤ), sum_Icc_succ_eq_add_endpoints]
    refine (add_le_add le_rfl ih).trans ?_
    simp only [invSq, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg,
      inv_neg, neg_sq, Nat.cast_succ]
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) M]

private theorem inverse_sum (S : Finset ℤ) (n : ℤ) :
    (∑ l ∈ S, invSq (n-l)) ≤ 4 := by
  let T := S.image (Equiv.subLeft n)
  let M := T.sup Int.natAbs
  have incl : T ⊆ Icc (-(M : ℤ)) M := by
    intro j hj
    have : j.natAbs ≤ M := le_sup (f := Int.natAbs) hj
    rw [mem_Icc]
    omega
  have eq : (∑ l ∈ S, invSq (n-l)) = ∑ j ∈ T, invSq j :=
    (sum_image (Equiv.subLeft n).injective.injOn).symm
  rw [eq]
  exact (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => sq_nonneg _)).trans
    ((interval M).trans (sub_le_self _ (by positivity)))

/-- Any shear launch, with arbitrary coefficients in its two bands,
obeys a fixed bound in terms of the squared ordered input estimates.
This limits the stronger row test even when actual deletions cost little. -/
theorem output_sq (b : Launch) (n : ℤ) :
    ‖bilinear b.state.val b.state.val (V n)‖^2 ≤ 4 * inputSquares b.state (V n) := by
  let g (l : ℤ) := profile 1 b.state.val (H (n-l)) ^ 2 *
    ‖b.state.val (V n - H (n-l))‖^2
  have paid : (∑ l ∈ b.C, g l) ≤ inputSquares b.state (V n) := by
    have inj : Function.Injective (fun l => H (n-l)) := by
      intro i j eq
      simpa [H] using eq
    have h := inputSquares_bound b.state (V n) (b.C.image fun l => H (n-l))
    rw [sum_image inj.injOn] at h
    exact h
  have cost (l : ℤ) : ‖b.term n l‖^2 ≤ invSq (n-l) * g l := by
    have eq : V n - H (n-l) = V l := by simp [V,H]
    simp only [g, invSq, profile, pow_one, mul_pow, H_sq, eq, Launch.horizontal,
      Launch.row, X_norm, Z_norm, Launch.term, norm_mul, norm_neg, Complex.norm_I, one_pow]
    by_cases z : n-l = 0
    · simp [z,b.a0]
    have nz : ((n-l : ℤ) : ℝ) ≠ 0 := by exact_mod_cast z
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ nz]
    simp
  rw [b.load_eq, Z_norm, Launch.load]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  exact (sum_sq_le_sum_mul_sum_of_sq_le_mul b.C
    (fun l _ => show 0 ≤ invSq (n-l) from sq_nonneg _)
    (fun l _ => show 0 ≤ g l by unfold g; positivity) (fun l _ => cost l)).trans
    (mul_le_mul (inverse_sum b.C n) paid (sum_nonneg fun _ _ => by unfold g; positivity)
      (by norm_num))

end
end APulso.SharedShear
