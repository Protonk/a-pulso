import APulso.TerminalDates

/-! The dates work simultaneously for every order within each pair
and every allowed coefficient. Only the cancellation uses limiting
responses. -/

namespace APulso.TerminalList
open Set Filter TerminalDigit TerminalHead TerminalDates
open scoped Topology InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E} {s T : ℝ} {a b K t p c : ℕ → ℝ}

/-- Both orders are allowed at each place. -/
def Choices (a b t p c : ℕ → ℝ) : Prop :=
  ∀ n, ((t n = a n ∧ p n = b n) ∨ (t n = b n ∧ p n = a n)) ∧ |c n| ≤ 1

def letters (X : ℝ → E) (t p c : ℕ → ℝ) (n : ℕ) :=
  mix (X (t n)) (X (p n)) (c n)

theorem Choices.bound (order : Choices a b t p c) (X : ℝ → E) (n : ℕ) :
    ‖letters X t p c n‖ ≤ 1 :=
  mix_le _ _ (order n).2

theorem Choices.here (order : Choices a b t p c) (n : ℕ) :
    (t n = a n ∨ t n = b n) ∧ (p n = a n ∨ p n = b n) := by
  have := (order n).1
  tauto

theorem location (d : Dates X s T a b K) (order : Choices a b t p c) (n : ℕ) :
    t n ∈ Icc (a n) (b n) := by
  rcases (order.here n).1 with h|h
  · exact h.symm ▸ left_mem_Icc.mpr (d.next n).1.le
  · exact h.symm ▸ right_mem_Icc.mpr (d.next n).1.le

theorem dates (d : Dates X s T a b K) (order : Choices a b t p c) :
    StrictMono t ∧ Tendsto t atTop (𝓝[<] T) := by
  have hi (n : ℕ) := (location d order n).2.trans_lt (d.next n).2
  refine ⟨strictMono_nat_of_lt_succ (fun n => ((location d order n).2.trans_lt
    (d.apart n)).trans_le (location d order (n+1)).1),tendsto_nhdsWithin_iff.mpr
      ⟨?_,Eventually.of_forall hi⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_nhdsWithin_iff.mp d.towards).1
    tendsto_const_nhds (fun n => (location d order n).1) (fun n => (hi n).le)

/-- A single place needs only the comparisons already made. -/
theorem at_pair (order : Choices a b t p c) (n : ℕ) {B : ℝ} (nn : 0 ≤ B)
    (old : ∀ i < n, ∀ r, r = a i ∨ r = b i →
      |inner ℝ (X (t n)) (unit (X r))| ≤ B)
    (big : (n:ℝ) + B < weight n * ‖X (t n)‖ / 48)
    (overlap : |inner ℝ (unit (X (t n))) (unit (X (p n)))| ≤ 1/4)
    (y : E) (later : ‖y - head (letters X t p c) (n+1)‖ ≤ (2/3 : ℝ) * weight (n+1)) :
    (n:ℝ) < (-1 : ℝ)^n * inner ℝ (X (t n)) y := by
  refine robust (n := n) (z := letters X t p c) (x := X (t n)) (past nn ?_)
    (gain (order n).2 overlap) big later
  intro i hi
  exact mix_bound (order i).2 (old i hi _ (order.here i).1)
    (old i hi _ (order.here i).2)

/-- At either chosen date, even replacing the whole remaining tail
by any vector in the indicated ball preserves the signed inequality. -/
theorem stable (d : Dates X s T a b K) (order : Choices a b t p c)
    (n : ℕ) (y : E) (later : ‖y - head (letters X t p c) (n+1)‖ ≤ (2/3 : ℝ) * weight (n+1)) :
    (n:ℝ) < (-1 : ℝ)^n * inner ℝ (X (t n)) y := by
  have ht : t n ∈ Ico s T :=
    ⟨(d.start n).1.le.trans (location d order n).1,
      (location d order n).2.trans_lt (d.next n).2⟩
  have overlap : |inner ℝ (unit (X (t n))) (unit (X (p n)))| ≤ 1/4 := by
    rcases (order n).1 with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f]; exact d.overlap n
    · rw [e,f,real_inner_comm]; exact d.overlap n
  exact at_pair order n (d.nonneg n) (fun i hi r hr => d.past n i hi r hr _ ht)
    (d.big n _ (order.here n).1) overlap y later

theorem alternates [CompleteSpace E] (d : Dates X s T a b K) (order : Choices a b t p c)
    (n : ℕ) :
    (n:ℝ) < (-1 : ℝ)^n * inner ℝ (X (t n)) (value (letters X t p c)) :=
  stable d order n _ (tail (order.bound X) _)

/-- Use limiting values only now. There is a choice cancelling every
fixed letter and therefore every fixed finite head. -/
theorem cancel (d : Dates X s T a b K) (fixed : Settles X s T) :
    ∃ t p c, Choices a b t p c ∧ ∀ n, Vanishes X T (letters X t p c n) := by
  have ha (n : ℕ) : a n ∈ Ico s T := Ioo_subset_Ico_self (d.start n)
  have hb (n : ℕ) : b n ∈ Ico s T :=
    ⟨((d.start n).1.trans (d.next n).1).le,(d.next n).2⟩
  choose t p c h using fun n => cancel_pair fixed (ha n) (hb n)
  exact ⟨t,p,c,fun n => ⟨(h n).1,(h n).2.1⟩,fun n => (h n).2.2⟩

end
end APulso.TerminalList
