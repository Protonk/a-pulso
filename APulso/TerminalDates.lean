import APulso.TerminalHead

/-! Select dates using only bounds on attained comparisons. The
terminal array, the order in each pair and the multiplier of the
second direction are all absent from the selection rule. -/

namespace APulso.TerminalDates
open Set Filter TerminalDigit TerminalHead
open scoped Topology InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E} {s T : ℝ}

/-- A separate allowance for each attained direction. -/
def Costs (X : ℝ → E) (s T : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ r ∈ Ico s T, ∀ t ∈ Ico s T, |inner ℝ (X t) (unit (X r))| ≤ C r

/-- The order a < b is chronological. A subsequent comparison can use
either of these as its first argument. -/
structure Dates (X : ℝ → E) (s T : ℝ) (a b : ℕ → ℝ) (K : ℕ → ℝ) : Prop where
  start : ∀ n, a n ∈ Ioo s T
  next : ∀ n, b n ∈ Ioo (a n) T
  apart : ∀ n, b n < a (n+1)
  towards : Tendsto a atTop (𝓝[<] T)
  nonneg : ∀ n, 0 ≤ K n
  overlap : ∀ n, |inner ℝ (unit (X (a n))) (unit (X (b n)))| ≤ 1/4
  big : ∀ n t, t = a n ∨ t = b n → (n:ℝ) + K n < weight n * ‖X t‖ / 48
  past : ∀ n i, i < n → ∀ r, r = a i ∨ r = b i →
    ∀ t ∈ Ico s T, |inner ℝ (X t) (unit (X r))| ≤ K n

private structure Stage (s T : ℝ) where
  date : ℝ
  here : date ∈ Ico s T
  allowance : ℝ
  nn : 0 ≤ allowance

private def Step (X : ℝ → E) (n : ℕ) (p : Stage s T) (a b : ℝ) :=
  a ∈ Ioo p.date T ∧ b ∈ Ioo a T ∧ T - 1/((n:ℝ)+1) < a ∧
  |inner ℝ (unit (X a)) (unit (X b))| ≤ 1/4 ∧
  ∀ t, t = a ∨ t = b → (n:ℝ) + p.allowance < weight n * ‖X t‖ / 48

private theorem step {C : ℝ → ℝ} (costs : Costs X s T C) (large : Large X T)
    (n : ℕ) (p : Stage s T) : ∃ a b, Step X n p a b := by
  let B := 48 * ((n:ℝ)+p.allowance) / weight n
  obtain ⟨a,ha,ba⟩ := large (max p.date (T - 1/((n:ℝ)+1)))
    (max_lt p.here.2 (sub_lt_self _ (by positivity))) B
  obtain ⟨pa,lo⟩ := max_lt_iff.mp ha.1
  obtain ⟨b,hb,bb⟩ := large a ha.2 (max B (4*C a))
  obtain ⟨high,big⟩ := max_lt_iff.mp bb
  refine ⟨a,b,⟨pa,ha.2⟩,hb,lo,?_,?_⟩
  · have sa := p.here.1.trans pa.le
    have d := costs a ⟨sa,ha.2⟩ b ⟨sa.trans hb.1.le,hb.2⟩
    have pos : 0 < ‖X b‖ := by linarith only [d,big,abs_nonneg (inner ℝ (X b) (unit (X a)))]
    rw [real_inner_comm,unit,real_inner_smul_left,abs_mul,
      abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
    linarith only [d,big]
  intro t ht
  have bound : B < ‖X t‖ := by rcases ht with rfl|rfl <;> assumption
  linarith only [(div_lt_iff₀ (pos n)).mp bound]

private def advance (C : ℝ → ℝ) {n : ℕ} {p : Stage s T} {a b : ℝ}
    (h : Step X n p a b) : Stage s T where
  date := b
  here := ⟨p.here.1.trans (h.1.1.trans h.2.1.1).le,h.2.1.2⟩
  allowance := max p.allowance (max (C a) (C b))
  nn := p.nn.trans (le_max_left ..)

theorem select {C : ℝ → ℝ} (st : s < T) (costs : Costs X s T C) (large : Large X T) :
    ∃ a b K, Dates X s T a b K := by
  choose first second h using step costs large
  let initial : Stage s T := ⟨s,⟨le_rfl,st⟩,0,le_rfl⟩
  let p : ℕ → Stage s T := Nat.rec initial (fun n w => advance C (h n w))
  let a (n : ℕ) := first n (p n)
  let b (n : ℕ) := second n (p n)
  let K (n : ℕ) := (p n).allowance
  have good (n : ℕ) : Step X n (p n) (a n) (b n) := h n (p n)
  have start (n : ℕ) : a n ∈ Ioo s T :=
    ⟨(p n).here.1.trans_lt (good n).1.1,(good n).1.2⟩
  have inc : Monotone K := monotone_nat_of_le_succ (fun n =>
    show K n ≤ max (K n) (max (C (a n)) (C (b n))) from le_max_left ..)
  refine ⟨a,b,K,start,fun n => (good n).2.1,fun n => (good (n+1)).1.1,?_,
    fun n => (p n).nn,fun n => (good n).2.2.2.1,fun n => (good n).2.2.2.2,?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => (start n).2)⟩
    have low := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub T
    rw [sub_zero] at low
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun n => (good n).2.2.1.le) (fun n => (start n).2.le)
  intro n i hi r hr t ht
  have earlier : max (C (a i)) (C (b i)) ≤ K (i+1) :=
    le_max_right (K i) _
  apply le_trans _ (earlier.trans (inc (Nat.succ_le_of_lt hi)))
  rcases hr with rfl|rfl
  · exact le_max_of_le_left (costs _ (Ioo_subset_Ico_self (start i)) _ ht)
  · exact le_max_of_le_right (costs _ ⟨((start i).1.trans (good i).2.1.1).le,
      (good i).2.1.2⟩ _ ht)

end
end APulso.TerminalDates
