import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin

/-! One suit with fourteen positions. A rank may be used once.
The order for a run is the ordinary order of the lifted positions. -/

namespace APulso.Ace

abbrev Rank := Fin 13
abbrev Hand := Finset Rank

inductive Side where
  | low
  | high
  deriving DecidableEq

open Side

/-- Ranks are numbered from the ace at zero to the king at twelve. -/
def position (s : Side) (c : Rank) : Fin 14 :=
  if c = 0 ∧ s = high then 13 else c.castSucc

/-- The unused lift of the ace, even with all thirteen cards present. -/
def hole (s : Side) : Fin 14 := if s = low then 13 else 0

theorem recover (s : Side) (c : Rank) : (position s c).val % 13 = c.val := by
  unfold position
  split
  · rename_i h
    rw [h.1]
    decide
  · exact Nat.mod_eq_of_lt c.isLt

theorem distinct (s : Side) : Function.Injective (position s) := by
  intro c d eq
  apply Fin.ext
  rw [← recover s c, ← recover s d, eq]

theorem one_hole (s : Side) (i : Fin 14) :
    (∃ c : Rank, position s c = i) ↔ i ≠ hole s := by
  cases s <;> revert i <;> decide

theorem no_wrap (s : Side) :
    ¬ ((position s 12).val + 1 = (position s 0).val ∧
      (position s 0).val + 1 = (position s 1).val) := by
  cases s <;> decide

def table (s : Side) (h : Hand) : Finset ℕ := h.image fun c => (position s c).val

/-- Every maximal run has length at least three exactly when every
occupied position lies in a consecutive triple. Use natural indices
so a triple cannot cross the cut. -/
abbrev Complete (s : Side) (h : Hand) : Prop :=
  let t := table s h
  ∀ i ∈ t, ∃ j ∈ Finset.range 12, j ≤ i ∧ i ≤ j + 2 ∧
    j ∈ t ∧ j + 1 ∈ t ∧ j + 2 ∈ t

def value (i : Fin 14) : ℕ := if i = 13 then 15 else min (i.val + 1) 10

def score (s : Side) (h : Hand) : ℕ := ∑ c ∈ h, value (position s c)

theorem lift_bonus (h : Hand) (ha : 0 ∈ h) : score high h = score low h + 14 := by
  have val (c : Rank) : value (position high c) =
      value (position low c) + if c = 0 then 14 else 0 := by
    by_cases zero : c = 0
    · subst c
      decide
    · simp [position, zero]
  simp [score, val, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem (0 : Rank) ha]
  · simp
  · intro c _ hc
    simp [hc]

def play (s : Side) (h : Hand) : Option ℕ :=
  if Complete s h then some (score s h) else none

/-- A zero fallback for a hand with no complete play. -/
def best (h : Hand) : ℕ := max ((play low h).getD 0) ((play high h).getD 0)

/-- Subtract this amount for cards still in hand at the close. -/
def penalty (h : Hand) : ℕ := score high h

theorem ace_values :
    score low {0} = 1 ∧ score high {0} = 15 ∧ penalty {0} = 15 := by decide

theorem full_suit :
    play low Finset.univ = some 85 ∧ play high Finset.univ = some 99 := by decide

def sixHearts : Hand := {0, 1, 2, 10, 11, 12}
def sevenHearts : Hand := insert 3 sixHearts

theorem six : play low sixHearts = some 36 ∧ play high sixHearts = none := by decide

theorem seven : play low sevenHearts = some 40 ∧ play high sevenHearts = some 54 := by decide

theorem move : best sevenHearts = best sixHearts + 18 := by
  simp [best, six.1, six.2, seven.1, seven.2]

theorem continuations (s : Side) :
    Complete s (insert 4 sevenHearts) ∧ Complete s (insert 9 sevenHearts) := by
  cases s <;> decide

/-- Remove one ordinary card, numbered 2 through 13. At the two
extremes one run can disappear altogether. -/
def without (j : Fin 12) : Hand := Finset.univ.erase j.succ

/-- The missing card and the unused end are distinct vacancies. -/
theorem vacancies (s : Side) (j : Fin 12) (i : Fin 14) :
    i.val ∉ table s (without j) ↔ i = hole s ∨ i = position s j.succ := by
  rw [table, Finset.mem_image]
  constructor
  · intro h
    by_cases e : i = hole s
    · exact Or.inl e
    obtain ⟨c, rfl⟩ := (one_hole s i).mpr e
    by_cases hc : c = j.succ
    · exact Or.inr (congrArg _ hc)
    exact (h ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩, rfl⟩).elim
  · rintro (rfl | rfl) ⟨c, hc, hi⟩
    · exact (one_hole s (hole s)).mp ⟨c, Fin.ext hi⟩ rfl
    · exact (Finset.mem_erase.mp hc).1 (distinct s (Fin.ext hi))

theorem low_gap (j : Fin 12) :
    Complete low (without j) ↔ (4 ≤ j.val + 2 ∧ j.val + 2 ≤ 10) ∨ j.val + 2 = 13 := by
  revert j
  decide

theorem high_gap (j : Fin 12) :
    Complete high (without j) ↔ j.val + 2 = 2 ∨ (5 ≤ j.val + 2 ∧ j.val + 2 ≤ 11) := by
  revert j
  decide

theorem both (j : Fin 12) :
    (Complete low (without j) ∧ Complete high (without j)) ↔
      5 ≤ j.val + 2 ∧ j.val + 2 ≤ 10 := by
  rw [low_gap, high_gap]
  omega

/-- At step i leave out rank i+4, from four to jack inclusive. -/
def walkHand (i : Fin 8) : Hand := without ⟨i.val + 2, by omega⟩

def Legal (a : Fin 8 → Side) : Prop := ∀ i, Complete (a i) (walkHand i)

def Changes (a : Fin 8 → Side) (j : Fin 7) : Prop :=
  a j.castSucc ≠ a j.succ

/-- Even walks that change back must change somewhere. -/
theorem must_change {a : Fin 8 → Side} (ok : Legal a) : ∃ j, Changes a j := by
  have start : a 0 = low := by
    have h := ok 0
    cases e : a 0 with
    | low => rfl
    | high => rw [e] at h; exact absurd h (by decide)
  have stop : a 7 = high := by
    have h := ok 7
    cases e : a 7 with
    | high => rfl
    | low => rw [e] at h; exact absurd h (by decide)
  by_contra no
  have step (j : Fin 7) : a j.castSucc = a j.succ :=
    Classical.byContradiction (fun ne => no ⟨j,ne⟩)
  have all (i : Fin 8) : a i = low := by
    induction i using Fin.induction with
    | zero => exact start
    | succ j ih => exact (step j).symm.trans ih
  exact absurd (stop.symm.trans (all 7)) (by decide)

/-- Any one of the seven transitions can be the only change. -/
theorem choose_change (j : Fin 7) :
    ∃ a, Legal a ∧ ∀ k, Changes a k ↔ k = j := by
  refine ⟨fun i => if i.val ≤ j.val then low else high, ?_, ?_⟩
  · intro i
    dsimp only [walkHand]
    split
    · rw [low_gap]
      dsimp
      omega
    · rw [high_gap]
      dsimp
      omega
  · intro k
    unfold Changes
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp <;> omega

end APulso.Ace
