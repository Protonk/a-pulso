import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Record both input names at every split, even along a relay.
The weight of the forbidden list pays for avoiding previously used
names. A bound on the remaining rank at each hop gives a geometric
bound on the weight of all new names along one leg. -/

namespace APulso.RelayChoice
open Finset
noncomputable section

/-- Each of the 2^d−1 legs costs at most four, independently of its rank. -/
def budget (d : ℕ) : ℝ := 4 * (2 ^ d - 1)

/-- The first leg starts at rank n. At the branching both children
may have arbitrarily large initial ranks. -/
def allowance : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, n => 4 * (1 - (1/2 : ℝ) ^ n) + 2 * budget d

theorem allowance_le (d n : ℕ) : allowance d n ≤ budget d := by
  cases d with
  | zero => simp [allowance, budget]
  | succ d =>
    rw [allowance, budget, budget, pow_succ]
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n]

private theorem budget_nn (d : ℕ) : 0 ≤ budget d :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

private theorem leg (d n : ℕ) :
    2 * (1/2 : ℝ) ^ n + 2 * budget d ≤ allowance (d+1) (n+1) := by
  rw [allowance, pow_succ]
  linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (n := n)]

private theorem shorter (d n i : ℕ) (hi : i ≤ n) :
    2 * (1/2 : ℝ) ^ n + allowance (d+1) i ≤ allowance (d+1) (n+1) := by
  rw [allowance, allowance, pow_succ]
  linarith only [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hi]

variable {Node Key : Type*} [DecidableEq Key]

/-- The last two indices count the splits and record their input names.
The same pair of names is recorded whether one follows one input or both. -/
inductive History (key : Node → Key) (split : Node → Node → Node → Prop) :
    ℕ → Node → ℕ → Finset Key → Prop where
  | stop (x : Node) : History key split 0 x 0 ∅
  | relay {d x p q y j S} (step : split x p q) (follow : y = p ∨ y = q)
      (h : History key split (d+1) y j S) :
      History key split (d+1) x (j+1) (insert (key p) (insert (key q) S))
  | both {d x p q i j S T} (step : split x p q)
      (hp : History key split d p i S) (hq : History key split d q j T) :
      History key split (d+1) x (i+j+1) (insert (key p) (insert (key q) (S ∪ T)))

/-- At rank n+1 both new names can be chosen with weight at most 2⁻ⁿ.
For reciprocal frequency this asks for input lengths at least 2ⁿ. -/
def Choice (key : Node → Key) (split : Node → Node → Node → Prop)
    (marked : ℕ → ℕ → Node → Prop) (w : Key → ℝ) (K : ℝ) : Prop :=
  ∀ d n x, marked (d+1) (n+1) x → ∀ F : Finset Key, (∑ a ∈ F, w a) ≤ K →
    ∃ p q, split x p q ∧ key p ≠ key q ∧ key p ∉ F ∧ key q ∉ F ∧
      w (key p) ≤ (1/2 : ℝ) ^ n ∧ w (key q) ≤ (1/2 : ℝ) ^ n ∧
      (((∃ i, marked d i p) ∧ (∃ i, marked d i q)) ∨
        ∃ y, (y = p ∨ y = q) ∧ ∃ i ≤ n, marked (d+1) i y)

variable {w : Key → ℝ} {F S T : Finset Key} {i j : ℕ} {A B : ℝ}

/-- The full cardinality certifies that no two input occurrences
anywhere in the history share a name. -/
structure Record (w : Key → ℝ) (F : Finset Key) (A : ℝ) (i : ℕ) (S : Finset Key) : Prop where
  fresh : Disjoint F S
  card : S.card = 2 * i
  cost : (∑ a ∈ S, w a) ≤ A

private theorem Record.join (s : Record w F A i S) (t : Record w (F ∪ S) B j T) :
    Record w F (A+B) (i+j) (S ∪ T) := by
  obtain ⟨ft, st⟩ := disjoint_union_left.mp t.fresh
  refine ⟨disjoint_union_right.mpr ⟨s.fresh, ft⟩, ?_, ?_⟩
  · rw [card_union_of_disjoint st, s.card, t.card, Nat.mul_add]
  · rw [sum_union st]
    exact add_le_add s.cost t.cost

private theorem Record.prepend {p q : Key} (ne : p ≠ q) (fp : p ∉ F) (fq : q ∉ F)
    (h : Record w (insert p (insert q F)) A i S) (room : w p + w q + A ≤ B) :
    Record w F B (i+1) (insert p (insert q S)) := by
  obtain ⟨ps, qs, fs⟩ := by simpa only [disjoint_insert_left] using h.fresh
  have fresh : p ∉ insert q S := by simp [ne, ps]
  refine ⟨?_, ?_, ?_⟩
  · simp [disjoint_insert_right, fp, fq, fs]
  · rw [card_insert_of_notMem fresh, card_insert_of_notMem qs, h.card]
    omega
  · rw [sum_insert fresh, sum_insert qs]
    linarith only [h.cost, room]

variable {key : Node → Key} {split : Node → Node → Node → Prop}
  {marked : ℕ → ℕ → Node → Prop} {K : ℝ}

/-- Reserve the cost of the remaining tree. A relay spends some of this
reserve and lowers rank. A branching divides the reserve between the
two children, with the entire first child's list forbidden to the second. -/
theorem select (choose : Choice key split marked w K)
    (empty : ∀ d x, ¬marked (d+1) 0 x) (d n : ℕ)
    (x : Node) (hx : marked d n x) (F : Finset Key)
    (room : (∑ a ∈ F, w a) + allowance d n ≤ K) :
    ∃ i S, History key split d x i S ∧ Record w F (allowance d n) i S := by
  induction d generalizing n x F with
  | zero => exact ⟨0, ∅, .stop _, by constructor <;> simp [allowance]⟩
  | succ d child =>
    induction n using Nat.strong_induction_on generalizing x F with
    | h n relay =>
      cases n with
      | zero => exact (empty d x hx).elim
      | succ n =>
        have head := leg d n
        have nn := budget_nn d
        have cap : (∑ a ∈ F, w a) ≤ K := by
          linarith only [room, head, nn, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n]
        obtain ⟨p,q,step,ne,fp,fq,wp,wq,next⟩ := choose d n x hx F cap
        let L := insert (key p) (insert (key q) F)
        have sumL : (∑ a ∈ L, w a) = w (key p) + (w (key q) + ∑ a ∈ F, w a) := by
          unfold L
          rw [sum_insert (by simp [ne, fp]), sum_insert fq]
        rcases next with ⟨⟨l, hl⟩, r, hr⟩ | ⟨y, side, m, hm, hy⟩
        · have left := allowance_le d l
          have right := allowance_le d r
          obtain ⟨i,S,hs,s⟩ := child l p hl L
            (by linarith only [room, sumL, head, left, nn, wp, wq])
          obtain ⟨j,T,ht,t⟩ := child r q hr (L ∪ S) (by
            rw [sum_union s.fresh]
            linarith only [room, sumL, head, left, right, wp, wq, s.cost])
          exact ⟨_, _, .both step hs ht, Record.prepend ne fp fq (s.join t)
            (by linarith only [head, left, right, wp, wq])⟩
        · have rest := shorter d n m hm
          obtain ⟨i,S,hs,s⟩ := relay m (Nat.lt_succ_of_le hm) y hy L
            (by linarith only [room, sumL, rest, wp, wq])
          exact ⟨_, _, .relay step side hs, Record.prepend ne fp fq s
            (by linarith only [rest, wp, wq])⟩

theorem distinct (choose : Choice key split marked w K)
    (empty : ∀ d x, ¬marked (d+1) 0 x) (d n : ℕ)
    (x : Node) (hx : marked d n x) (F : Finset Key)
    (room : (∑ a ∈ F, w a) + budget d ≤ K) :
    ∃ i S, History key split d x i S ∧ Disjoint F S ∧
      S.card = 2 * i ∧ (∑ a ∈ S, w a) ≤ 4 * (2 ^ d - 1) := by
  obtain ⟨i,S,h,r⟩ := select choose empty d n x hx F ((add_le_add_right
    (allowance_le d n) _).trans room)
  exact ⟨i,S,h,r.fresh,r.card,r.cost.trans (allowance_le d n)⟩

end
end APulso.RelayChoice
