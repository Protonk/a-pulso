import APulso.TerminalComparison

/-! Testing another date uses only the current negative Laplacian
and a finite set of attained directions. No trace, force budget or
distance to the end occurs in the test. -/

namespace APulso.TerminalSelection
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set Filter TerminalLaplacian TerminalComparison
open TerminalRows TerminalJoin TerminalDigit TerminalList TerminalHead
open scoped Topology InnerProductSpace TerminalPartner
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E} {F : Finset ℝ} {n : ℕ} {r : ℝ}

/-- Equivalently, use the maximum of zero and the finitely many
absolute inner products in place of B. -/
def Pass (X : ℝ → E) (F : Finset ℝ) (n : ℕ) (t : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ (∀ q ∈ F, |inner ℝ (X t) (unit (X q))| ≤ B) ∧
    (n:ℝ) + B < TerminalHead.weight n * ‖X t‖ / 48

omit [InnerProductSpace ℝ E] in
private theorem reduce {B : ℝ}
    (big : (n:ℝ) + B < TerminalHead.weight n * ‖X r‖ / 48) :
    (n:ℝ) + B < ‖X r‖ / 48 := by
  have h : TerminalHead.weight n ≤ 1 :=
    pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  exact big.trans_le (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) h) (by norm_num))

theorem Pass.size (pass : Pass X F n r) : (n:ℝ) < ‖X r‖ / 48 := by
  obtain ⟨B,hB,_,big⟩ := pass
  exact (le_add_of_nonneg_right hB).trans_lt (reduce big)

/-- Including the first date when testing the second already gives
more separation than the comparison of a pair requires. -/
theorem Pass.overlap (pass : Pass X F n r) {q : ℝ} (hq : q ∈ F) :
    |inner ℝ (unit (X r)) (unit (X q))| < 1/48 := by
  obtain ⟨B,hB,old,big⟩ := pass
  have small := reduce big
  have pos : 0 < ‖X r‖ := by linarith only [small,hB,Nat.cast_nonneg (α := ℝ) n]
  rw [unit,real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_lt_iff₀ pos]
  linarith only [old q hq,small,Nat.cast_nonneg (α := ℝ) n]

/-- At the chosen date either member can go first. Both members
passed with all previous pairs included. -/
theorem Pass.stable {a b t p c : ℕ → ℝ} (order : Choices a b t p c)
    (pass : Pass X F n (t n)) (old : ∀ i < n, a i ∈ F ∧ b i ∈ F)
    (overlap : |inner ℝ (unit (X (t n))) (unit (X (p n)))| ≤ 1/4)
    (y : E) (later : ‖y - head (letters X t p c) (n+1)‖ ≤ (2/3 : ℝ) * TerminalHead.weight (n+1)) :
    (n:ℝ) < (-1 : ℝ)^n * inner ℝ (X (t n)) y := by
  obtain ⟨B,hB,bound,big⟩ := pass
  refine at_pair order n hB (fun i hi q hq => bound q ?_) big overlap y later
  rcases hq with rfl|rfl
  · exact (old i hi).1
  · exact (old i hi).2

variable {u g : ℝ → State} {s T : ℝ}

/-- No finite choice of earlier dates can prevent another step on a
failed join. The bound used in this proof is absent from Pass. -/
theorem extend (h : Run u g s T) (miss : ¬ Joins u g s T)
    (prior : ∀ q ∈ F, q ∈ Ico s T) (n : ℕ) (r : ℝ) (hr : r < T) :
    ∃ t ∈ Ioo (max s r) T, Pass (path u) F n t := by
  let C := TerminalPartner.allowance u g s T
  obtain ⟨K,cap⟩ := (F.finite_toSet.image C).bddAbove
  let B := max 0 K
  obtain ⟨t,ht,large⟩ := TerminalPartner.large h miss (max s r) (max_lt h.lt hr)
    (48*((n:ℝ)+B) / TerminalHead.weight n)
  refine ⟨t,ht,B,le_max_left ..,?_,?_⟩
  · intro q hq
    apply (TerminalPartner.costs h q (prior q hq) t
      ⟨(max_lt_iff.mp ht.1).1.le,ht.2⟩).trans
    exact le_max_of_le_right (cap (mem_image_of_mem C hq))
  change _ < TerminalHead.weight n * ‖lap (u t)‖ / 48
  linarith only [(div_lt_iff₀ (TerminalHead.pos n)).mp large]

theorem bounded (h : Run u g s T) (join : Joins u g s T) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ F : Finset ℝ, ∀ t ∈ Ico s T, ¬ Pass (path u) F n t := by
  obtain ⟨B,cap⟩ := (TerminalLaplacian.criterion h).mp join
  obtain ⟨N,hi⟩ := exists_nat_gt (B/48)
  refine ⟨N,fun n hn F t ht pass => ?_⟩
  have large : (n:ℝ) < ‖lap (u t)‖ / 48 := pass.size
  linarith only [large,cap t ht,hi,show (N:ℝ) ≤ n from Nat.cast_le.mpr hn]

/-- Even an unordered family of successful samples approaches T.
No rate of approach is built into the rule. -/
theorem towards (h : Run u g s T) {f : ℕ → Finset ℝ} {t : ℕ → ℝ}
    (here : ∀ n, t n ∈ Ico s T) (passes : ∀ n, Pass (path u) (f n) n (t n)) :
    Tendsto t atTop (𝓝[<] T) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,
    Eventually.of_forall (fun n => (here n).2)⟩
  · intro b hb
    let r := max s b
    have hr : r ∈ Ico s T := ⟨le_max_left ..,max_lt h.lt hb⟩
    have cont := ((lowerOperator 1).continuous.comp_continuousOn (h.arc r hr).regular).norm
    obtain ⟨K,cap⟩ := isCompact_Icc.bddAbove_image cont
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (K/48))]
      with n hn
    by_contra! bad
    have small : ‖lap (u (t n))‖ ≤ K := cap (mem_image_of_mem _
      (show t n ∈ Icc s r from ⟨(here n).1,bad.trans (le_max_right s b)⟩))
    have high : (n:ℝ) < ‖lap (u (t n))‖ / 48 := (passes n).size
    linarith only [small,high,show K/48 < (n:ℝ) from hn]
  intro b hb
  exact Eventually.of_forall fun n => (here n).2.trans hb

end
end APulso.TerminalSelection
