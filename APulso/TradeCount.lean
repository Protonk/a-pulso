import APulso.TradeBudget
import APulso.TradeOrder

/-! A finite set of suppliers earns credit on both legs. The same
set must clear the bound on named reflection classes. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Finset Filter Real
noncomputable section

variable {u g : ℝ → State} {s T b₀ A ε l δ c : ℝ} {k n : ℕ}
    {V C D : Lattice → ℝ} {F : Finset Lattice} (I : Trade u s T F 1)

/-- The dates refer to the same key on each side. The weights m
use units of the company's net import, with debits already removed. -/
def Suppliers (b₀ c : ℝ) (n : ℕ) (H : Finset Lattice) (D : Lattice → ℝ) : Prop :=
  ∃ W : Finset Lattice, Disjoint W (F ∪ withReflections H) ∧
    n < (W.image fun p => ({p,-p} : Finset Lattice)).card ∧
    ∃ m : Lattice → ℝ, c < ∑ p ∈ W, m p ∧
      ∀ p ∈ W, 0 < m p ∧ m p + D p ≤ I.net p ∧ I.dates b₀ p (m p)

theorem suppliers (top : Orders u g s b₀ T V C A l ε k)
    (start : b₀ < I.a) (size : l^2 * (F.card : ℝ) ≤ k)
    (guards : ∀ q ∈ Set.Icc I.a I.b, ∀ i ∈ F,
      historyCost C A k (u q) i < l * LineWork.work (u q) i)
    {N : ℝ → ℝ} (share : ∀ q ∈ Set.Icc I.a I.b, ShareBound (u q) F 1 l k (N q))
    (nn : ∀ p, 0 ≤ D p) (spent : HasSum D δ) (H : Finset Lattice)
    (cap : l*√((2 * (n:ℝ))/k) ≤ c)
    (room : price A ε * (c + ∑ p ∈ withReflections H, I.paid p) + l/2 < 1-δ) :
    I.Suppliers b₀ c n H D := by
  let m := I.funded C A ε D
  have mp (p) : 0 ≤ m p := I.funded_nn p
  have bound (p) : m p ≤ I.backed b₀ D p := I.funded_le top start size nn p
  have charge (p) : m p ≤ I.paid p := (bound p).trans (I.backed_le top.run nn p)
  have big := lt_of_add_lt_add_right (room.trans_le (I.funded_sum top start size guards nn spent))
  have gt := lt_of_mul_lt_mul_left big (zero_le_one.trans (price_lower top.factor top.accuracy))
  obtain ⟨U,hu⟩ := ((I.funded_summable top start size nn).hasSum.eventually (lt_mem_nhds gt)).exists
  let W := U.filter fun p => p ∉ withReflections H ∧ 0 < m p
  have mem (p) : p ∈ W ↔ p ∈ U ∧ p ∉ withReflections H ∧ 0 < m p := mem_filter
  have mass : c < ∑ p ∈ W, m p := by
    have weak : (∑ p ∈ U, m p) ≤ (∑ p ∈ W, m p) + ∑ p ∈ withReflections H, I.paid p := by
      let f (p : Lattice) := if p ∈ withReflections H then I.paid p else 0
      have rest : ∑ p ∈ U, f p ≤ ∑ p ∈ withReflections H, I.paid p := by
        simp only [f,← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
          (fun p _ _ => I.paid_nn p)
      refine le_trans ?_ (add_le_add le_rfl rest)
      unfold W
      rw [sum_filter,← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      by_cases ph : p ∈ withReflections H
      · simpa [ph,f] using charge p
      by_cases pos : 0 < m p
      · simp [ph,pos,f]
      simp [ph,pos,f,le_of_not_gt pos]
    exact lt_of_add_lt_add_right (lt_of_lt_of_le hu weak)
  have count : n < (W.image fun p => ({p,-p} : Finset Lattice)).card := by
    have cn := (mul_nonneg top.fraction.1.le (sqrt_nonneg _)).trans cap
    have ne : W.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at mass
      exact mass.not_ge cn
    have le := (sum_le_sum (s := W) (fun p _ => charge p)).trans
      (sum_le_sum_of_subset_of_nonneg (show W ⊆ withReflections W from subset_union_left)
        (fun p _ _ => I.paid_nn p))
    apply lt_of_not_ge
    intro small
    exact mass.not_ge (le.trans ((I.named_paid top.run share ne).le.trans
      ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) zero_le_two) (Nat.cast_nonneg _)))
          top.fraction.1.le).trans cap)))
  refine ⟨W,disjoint_left.mpr ?_,count,m,mass,?_⟩
  · intro p hp h
    have pos := (mem p).mp hp
    exact (I.funded_dates top start size nn p pos.2.2).1 ((mem_union.mp h).resolve_right pos.2.1)
  intro p hp
  have pos := ((mem p).mp hp).2.2
  refine ⟨pos,?_,(I.funded_dates top start size nn p pos).2⟩
  have le : m p ≤ max (I.net p - D p) 0 := (bound p).trans (min_le_left ..)
  exact le_sub_iff_add_le.mp ((le_max_iff.mp le).resolve_right pos.not_ge)

theorem class_cap {d : ℕ} (kp : 0 < k) (size : 2*d ≤ 9801*k) :
    (1/100:ℝ)*√((2 * (d:ℝ))/k) ≤ 99/100 := by
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have root : √((2 * (d:ℝ))/k) ≤ 99 := by
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num,(div_le_iff₀ kp').mpr ?_⟩
    norm_num
    exact_mod_cast size
  linarith only [root]

theorem remainder_cap (big : 21200 ≤ k) :
    (1/100:ℝ)*√((2 * (25450600:ℕ) : ℝ)/k) ≤ 49/100 := by
  have kp : 0 < k := by omega
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have bound : (21200:ℝ) ≤ k := by exact_mod_cast big
  have root : √((2 * (25450600:ℕ) : ℝ)/k) ≤ 49 := by
    refine sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ kp').mpr ?_⟩
    norm_num
    linarith only [bound]
  linarith only [root]

private theorem small_list {d : ℕ} (kp : 0 < k) (size : 2000000*d ≤ k) :
    (1/100:ℝ)*√((2 * (d:ℝ))/k) ≤ 1/100000 := by
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have root : √((2 * (d:ℝ))/k) ≤ 1/1000 := by
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num,(div_le_iff₀ kp').mpr ?_⟩
    have : 2000000*(d:ℝ) ≤ k := by exact_mod_cast size
    linarith only [this]
  linarith only [root]

theorem sample (I : Trade u s T F 1) (J : Trade u s T F (-1)) {V C : Lattice → ℝ}
    (top : Orders u g s b₀ T V C 1000000 (1/100) (1/200) k)
    (start : b₀ < I.a) (size : F.card ≤ k)
    (guards : ∀ q ∈ Set.Icc I.a I.b, ∀ i ∈ F,
      historyCost C 1000000 k (u q) i < 1/100 * LineWork.work (u q) i)
    {N : ℝ → ℝ} (share : ∀ q ∈ Set.Icc I.a I.b, ShareBound (u q) F 1 (1/100) k (N q))
    (big : 21200 ≤ k) (cost : 2000000 * H.card ≤ k) :
    I.Suppliers b₀ (99/100) 103890600 H 0 ∧
      (1/2 ≤ I.overlap J ∨ I.Suppliers b₀ (49/100) 25450600 H (I.credit J)) := by
  have kp : 0 < k := by omega
  have sz : (1/100:ℝ)^2 * F.card ≤ k :=
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)).trans (Nat.cast_le.mpr size)
  have tiny : (∑ p ∈ withReflections H, I.paid p) ≤ 1/100000 := by
    rcases H.eq_empty_or_nonempty with h|h
    · rw [h,I.named_paid_empty]
      norm_num
    exact (I.named_paid top.run share h).le.trans
      (small_list kp ((Nat.mul_le_mul_left _ Finset.card_image_le).trans cost))
  constructor
  · refine I.suppliers top start sz guards share (fun _ => le_rfl) hasSum_zero H
      (class_cap kp (by omega)) ?_
    norm_num [price]
    linarith only [tiny]
  refine or_iff_not_imp_left.mpr fun low => I.suppliers top start sz guards share
    (I.credit_nn J) (I.credit_summable J top.run).hasSum H ?_ ?_
  · exact remainder_cap big
  · change ¬ (1:ℝ)/2 ≤ ∑' p, I.credit J p at low
    norm_num [price]
    linarith only [tiny,lt_of_not_ge low]

end
end APulso.CutFlow.Trade
