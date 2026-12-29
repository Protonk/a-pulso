import APulso.RelayRank
import APulso.SupplyLabels

/-! Charge old endpoints by reciprocal length. A separate cube
of small inputs can be paid for at unit cost per point. -/

namespace APulso.RelayLoss
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot SupplyBound FourierProducts ReturnQuota SupplyLabels Finset
open scoped Classical
noncomputable section

def weight (a : Lattice) : ℝ := (max 1 (length a))⁻¹

def charge (k a : Lattice) : ℝ := min 1 (length k * weight a)

theorem weight_nn (a : Lattice) : 0 ≤ weight a :=
  inv_nonneg.mpr (le_max_of_le_left zero_le_one)

theorem charge_nn (k a : Lattice) : 0 ≤ charge k a :=
  le_min zero_le_one (mul_nonneg (norm_nonneg _) (weight_nn _))

/-- Either endpoint can pay. For a long endpoint use the output
estimate. For a short one use the transported derivative. -/
theorem single (u : State) {k : Lattice} (hk : k ≠ 0) (q a : Lattice)
    (ha : a = q ∨ a = k-q) :
    ‖incoming u k q‖ ^ 2 ≤ charge k a *
      (incomingDecay k q * (‖u.val q‖ * ‖u.val (k-q)‖) ^ 2) := by
  have k1 := frequency_gap hk
  have kn : 0 ≤ length k := norm_nonneg _
  have an : 0 ≤ length a := norm_nonneg _
  have ap : 0 < max 1 (length a) := zero_lt_one.trans_le (le_max_left _ _)
  unfold charge weight
  rw [← div_eq_mul_inv]
  rcases le_or_gt (max 1 (length a)) (length k) with small | big
  · rw [min_eq_left ((le_div_iff₀ ap).mpr (by simpa only [one_mul] using small)), one_mul]
    refine (incoming_bound u k q).trans ?_
    rw [profile, pow_one, mul_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  rw [min_eq_right ((div_le_one ap).mpr big.le), ← mul_assoc]
  have al : length k ≤ length a := by
    rcases max_choice (1:ℝ) (length a) with h | h
    · exact False.elim (by linarith)
    · rw [h] at big
      exact big.le
  have adec : length a ^ 2 ≤ incomingDecay k q := by
    rcases ha with rfl | rfl
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  have h : length k ^ 2 ≤ length k / max 1 (length a) * incomingDecay k q := by
    rw [max_eq_right (k1.trans al), div_mul_eq_mul_div,
      le_div_iff₀ (zero_lt_one.trans_le (k1.trans al))]
    calc
      _ = length k * (length k * length a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right al an).trans (by simpa [sq] using adec)) kn
  refine (pow_le_pow_left₀ (norm_nonneg _) (at_output u k q) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- Both orientations are removed together. -/
def hit (k : Lattice) (S : Finset Lattice) : Finset Lattice :=
  S ∪ S.image (Equiv.subLeft k)

theorem hit_iff (k q : Lattice) (S : Finset Lattice) :
    q ∈ hit k S ↔ q ∈ S ∨ k-q ∈ S := by
  rw [hit, mem_union, mem_image]
  refine or_congr_right ⟨?_, fun h => ⟨k-q,h,sub_sub_cancel k q⟩⟩
  rintro ⟨p,hp,rfl⟩
  simpa using hp

private def paid (k : Lattice) (S : Finset Lattice) (a : Lattice) :=
  if a ∈ S then charge k a else 0

private theorem paid_nn (k : Lattice) (S : Finset Lattice) (a : Lattice) :
    0 ≤ paid k S a := by unfold paid; split; exact charge_nn _ _; exact le_rfl

private theorem paid_le (k : Lattice) (S T : Finset Lattice) :
    ∑ a ∈ T, paid k S a ≤ ∑ a ∈ S, charge k a := by
  unfold paid
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun a h => (mem_filter.mp h).2)
    (fun _ _ _ => charge_nn _ _)

theorem cost (u : State) {k : Lattice} (hk : k ≠ 0) (S : Finset Lattice) :
    (∑ q ∈ hit k S, ‖incoming u k q‖) ^ 2 ≤
      4 * (∑ a ∈ S, charge k a) * inputSquares u k := by
  let D := hit k S
  let w q := paid k S q + paid k S (k-q)
  have sw : ∑ q ∈ D, w q ≤ 2 * ∑ a ∈ S, charge k a := by
    have rev := paid_le k S (D.image (Equiv.subLeft k))
    rw [sum_image (Equiv.subLeft k).injective.injOn] at rev
    rw [two_mul]
    unfold w
    rw [sum_add_distrib]
    exact add_le_add (paid_le k S D) rev
  let y q := incomingDecay k q * (‖u.val q‖ * ‖u.val (k-q)‖)^2
  have yn (q) : 0 ≤ y q := by unfold y incomingDecay; positivity
  have wn (q) : 0 ≤ w q := add_nonneg (paid_nn _ _ _) (paid_nn _ _ _)
  calc
    _ ≤ (∑ q ∈ D, w q) * ∑ q ∈ D, y q := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun q _ => wn q
      · exact fun q _ => yn q
      intro q hq
      rcases (hit_iff _ _ _).mp hq with m|m
      · refine (single u hk q q (.inl rfl)).trans (mul_le_mul_of_nonneg_right ?_ (yn _))
        exact (show charge k q = paid k S q from (if_pos m).symm).trans_le
          (le_add_of_nonneg_right (paid_nn _ _ _))
      · refine (single u hk q (k-q) (.inr rfl)).trans (mul_le_mul_of_nonneg_right ?_ (yn _))
        exact (show charge k (k-q) = paid k S (k-q) from (if_pos m).symm).trans_le
          (le_add_of_nonneg_left (paid_nn _ _ _))
    _ ≤ (2 * ∑ a ∈ S, charge k a) * (2 * inputSquares u k) :=
      mul_le_mul sw (weighted_sum u k D)
        (sum_nonneg fun q _ => yn q) ((sum_nonneg fun q _ => wn q).trans sw)
    _ = _ := by ring

def avoid (n : ℕ) (F : Finset Lattice) : Finset Lattice :=
  (F ∪ F.image Neg.neg) ∪ cube (2^n)

private theorem union_le (k : Lattice) (S T : Finset Lattice) :
    ∑ a ∈ S ∪ T, charge k a ≤ (∑ a ∈ S, charge k a) + ∑ a ∈ T, charge k a := by
  have nonneg : 0 ≤ ∑ a ∈ S ∩ T, charge k a := sum_nonneg fun _ _ => charge_nn _ _
  exact (le_add_of_nonneg_right nonneg).trans_eq sum_union_inter

theorem list_bound {k : Lattice} (hk : k ≠ 0) {n : ℕ}
    (rank : n+1 ≤ RelayRank.cap (length k)) (F : Finset Lattice) :
    ∑ a ∈ avoid n F, charge k a ≤
      length k * (2 * (∑ a ∈ F, weight a) + 27) := by
  have old : ∑ a ∈ F, charge k a ≤ length k * ∑ a ∈ F, weight a := by
    rw [mul_sum]
    exact sum_le_sum fun _ _ => min_le_right _ _
  have neg : (∑ a ∈ F.image Neg.neg, charge k a) = ∑ a ∈ F, charge k a := by
    rw [sum_image neg_injective.injOn]
    simp only [charge,weight,MildState.length_neg]
  have small : ∑ a ∈ cube (2^n), charge k a ≤ 27 * length k := by
    refine le_trans (b := ∑ _a ∈ cube (2^n), (1:ℝ))
      (sum_le_sum (fun _ _ => min_le_left _ _)) ?_
    simpa using RelayRank.cube_size (frequency_gap hk) rank
  refine (union_le k (F ∪ F.image Neg.neg) (cube (2^n))).trans ?_
  linarith only [union_le k F (F.image Neg.neg), neg, old, small]

theorem deleted (u : State) {k : Lattice} (hk : k ≠ 0) {n : ℕ}
    (rank : n+1 ≤ RelayRank.cap (length k)) (F : Finset Lattice) :
    (∑ q ∈ hit k (avoid n F), ‖incoming u k q‖) ^ 2 ≤
      (8 * (∑ a ∈ F, weight a) + 108) * (length k * inputSquares u k) := by
  exact (cost u hk _).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (list_bound hk rank F) (by norm_num : (0:ℝ) ≤ 4))
    (inputSquares_nn u k)).trans_eq (by ring))

/-- F need only contain one representative for each forbidden name. -/
def banned (n : ℕ) (F : Set Lattice) (p : Lattice) : Prop :=
  p ∈ F ∨ -p ∈ F ∨ p ∈ cube (2^n)

def removed (k : Lattice) (n : ℕ) (F : Set Lattice) : Set Lattice :=
  {q | banned n F q ∨ banned n F (k-q)}

def Budget (F : Set Lattice) (B : ℝ) : Prop :=
  ∀ S : Finset Lattice, (∀ a ∈ S, a ∈ F) → (∑ a ∈ S, weight a) ≤ B

/-- Even for an infinite list, a finite set of splits uses a finite
part of the list. -/
private theorem finite_cover (k : Lattice) (n : ℕ) (F : Set Lattice)
    (S : Finset Lattice) (sub : ∀ q ∈ S, q ∈ removed k n F) :
    ∃ T : Finset Lattice, (∀ a ∈ T, a ∈ F) ∧ S ⊆ hit k (avoid n T) := by
  let X := hit k S
  let T := (X ∪ X.image Neg.neg).filter (· ∈ F)
  have keep (p) (hp : p ∈ X) (bad : banned n F p) : p ∈ avoid n T := by
    rcases bad with old|neg|small
    · have h : p ∈ T := mem_filter.mpr ⟨mem_union_left _ hp,old⟩
      exact mem_union_left _ (mem_union_left _ h)
    · have h : -p ∈ T := mem_filter.mpr
        ⟨mem_union_right _ (mem_image_of_mem _ hp), neg⟩
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨-p,h,neg_neg p⟩))
    · exact mem_union_right _ small
  refine ⟨T, fun _ h => (mem_filter.mp h).2, fun q hq => (hit_iff ..).mpr ?_⟩
  rcases sub q hq with left|right
  · exact .inl (keep q (mem_union_left _ hq) left)
  · exact .inr (keep _ (mem_union_right _ (mem_image_of_mem (Equiv.subLeft k) hq)) right)

variable {u : State} {k : Lattice} {n : ℕ} {F : Set Lattice} {B : ℝ}

theorem loss (u : State) (hk : k ≠ 0)
    (rank : n+1 ≤ RelayRank.cap (length k)) (room : Budget F B) :
    (∑' q, if q ∈ removed k n F then ‖incoming u k q‖ else (0:ℝ)) ^ 2 ≤
      (8 * B + 108) * (length k * inputSquares u k) := by
  refine le_of_tendsto ((series u k (removed k n F)).hasSum.pow 2)
    (Filter.Eventually.of_forall fun S => ?_)
  change (∑ q ∈ S, if q ∈ removed k n F then ‖incoming u k q‖ else (0:ℝ)) ^ 2 ≤ _
  rw [← sum_filter]
  obtain ⟨T,sub,cover⟩ := finite_cover k n F (S.filter (· ∈ removed k n F))
    (fun _ h => (mem_filter.mp h).2)
  have mono := sum_le_sum_of_subset_of_nonneg cover (fun q _ _ => norm_nonneg (incoming u k q))
  refine ((pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) mono 2).trans
    (deleted u hk rank T)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [room T sub])
    (mul_nonneg (norm_nonneg _) (inputSquares_nn _ _))

variable {e : CVec} {M η δ : ℝ} {G : Set Lattice}

/-- The surviving component is measured against the same direction
and on the same passing dates, before choosing any individual pair. -/
theorem retained (hk : k ≠ 0) (he : ‖e‖ ≤ 1) (hM : 0 ≤ M) (hd : 0 < δ)
    (big : M * Real.sqrt (length k * inputSquares u k) < along e (bilinear u.val u.val k))
    (skip : (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) ≤
      η * along e (bilinear u.val u.val k))
    (rank : n+1 ≤ RelayRank.cap (length k)) (room : Budget F B)
    (reserve : 8 * B + 108 ≤ (δ * M)^2) :
    (1-η-δ) * along e (bilinear u.val u.val k) <
      along e (total u k (G \ removed k n F)) := by
  have nn := mul_nonneg (show 0 ≤ length k from norm_nonneg _) (inputSquares_nn u k)
  have cap := (loss u hk rank room).trans (mul_le_mul_of_nonneg_right reserve nn)
  have bound : (∑' q, if q ∈ removed k n F then ‖incoming u k q‖ else (0:ℝ)) ≤
      δ * M * Real.sqrt (length k * inputSquares u k) := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hd.le hM) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt nn]
    exact cap
  rw [mul_assoc] at bound
  have lt := bound.trans_lt (mul_lt_mul_of_pos_left big hd)
  linarith only [SupplyLabels.deficit u k he G (removed k n F), skip, lt]

/-- An eligible combined pair outside the forbidden names and the
small cube. The two reciprocal bounds pay for *both* new entries. -/
theorem fresh (hk : k ≠ 0) (he : ‖e‖ ≤ 1) (hM : 0 ≤ M) (hd : 0 < δ)
    (slack : η + δ < 1)
    (big : M * Real.sqrt (length k * inputSquares u k) < along e (bilinear u.val u.val k))
    (skip : (∑' q, Gᶜ.indicator (fun r => ‖incoming u k r‖) q) ≤
      η * along e (bilinear u.val u.val k))
    (symm : ∀ q ∈ G, k-q ∈ G)
    (rank : n+1 ≤ RelayRank.cap (length k)) (room : Budget F B)
    (reserve : 8 * B + 108 ≤ (δ * M)^2) :
    ∃ q ∈ G, ¬banned n F q ∧ ¬banned n F (k-q) ∧
      weight q ≤ (1/2:ℝ)^n ∧ weight (k-q) ≤ (1/2:ℝ)^n ∧
      0 < along e (combined u (k-q) q) := by
  have pos := (mul_pos (by linarith : 0 < 1-η-δ)
    ((mul_nonneg hM (Real.sqrt_nonneg _)).trans_lt big)).trans
      (retained hk he hM hd big skip rank room reserve)
  have both (q) (h : q ∈ G \ removed k n F) : k-q ∈ G \ removed k n F := by
    refine ⟨symm q h.1, ?_⟩
    simpa only [removed,Set.mem_ofPred_eq,sub_sub_cancel,or_comm] using h.2
  obtain ⟨q, ⟨g, no⟩, good⟩ := combined_positive both pos
  have a : ¬banned n F q := fun h => no (.inl h)
  have b : ¬banned n F (k-q) := fun h => no (.inr h)
  exact ⟨q,g,a,b,RelayRank.outside fun m => a (.inr (.inr m)),
    RelayRank.outside fun m => b (.inr (.inr m)),good⟩

end
end APulso.RelayLoss
