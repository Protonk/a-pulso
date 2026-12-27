import APulso.ForcedValue
import APulso.SeparatedPairs
import APulso.TestDistance

/-! For a fixed test the comparison must already be uniform in the
starting state and date. The threshold may depend on the test. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Set Filter
noncomputable section

theorem StableTest.le_deficit {φ : State → ℝ} (test : StableTest φ) (x y : State) :
    |φ x - φ y| ≤ deficit y x := by
  refine le_min (abs_sub_le_iff.mpr ⟨?_, ?_⟩) (test.lip x y)
  · exact (sub_le_self _ (test.range y).1).trans (test.range x).2
  · exact (sub_le_self _ (test.range x).1).trans (test.range y).2

private theorem detect_pairs (x y : ℕ → State) {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ n, δ ≤ deficit (x n) (y n)) :
    ∃ φ, StableTest φ ∧ ∃ᶠ n in atTop, min 1 (δ / 4) ≤ |φ (x n) - φ (y n)| := by
  have zero (a : State) : deficit a a = 0 := by simp [deficit, minusOne, negativeRow]
  have swap (a b : State) : deficit a b ≤ deficit b a := by
    have h := (stable_deficit a).le_deficit a b
    rw [abs_sub_comm, zero, sub_zero, abs_of_nonneg ((stable_deficit a).range b).1] at h
    exact h
  have symm (a b : State) := le_antisymm (swap a b) (swap b a)
  have tri (a b c : State) : deficit a c ≤ deficit a b + deficit b c := by
    linarith [(le_abs_self _).trans ((stable_deficit a).le_deficit c b)]
  obtain ⟨φ, range, lip, often⟩ := separatedPairs deficit zero symm tri x y hδ gap
  refine ⟨φ, ⟨range, fun a b => ?_⟩, often⟩
  exact (lip a b).trans ((symm a b).le.trans (min_le_right _ _))

/-- Once the discounts agree closely, a large discrepancy in any reply
forces a gap between states. The same pair then works for every other test. -/
private theorem bad_pair {g : ℝ → State} {a : State} {t ε : ℝ} {φ : State → ℝ}
    (test : StableTest φ)
    (one : |forcedValue g 0 t (fun _ => 1) a - coastValue t (fun _ => 1) a| < ε / 2)
    (bad : ε ≤ |forcedValue g 0 t φ a - coastValue t φ a|) :
    ∃ x y : State, ε / 2 ≤ deficit x y ∧ ∀ ψ, StableTest ψ →
      ε / 2 * |ψ x - ψ y| ≤ |forcedValue g 0 t ψ a - coastValue t ψ a| +
        |forcedValue g 0 t (fun _ => 1) a - coastValue t (fun _ => 1) a| := by
  -- A zero weight kills the entire functional. The argument a in that
  -- representation is a dummy variable, never a velocity at a missing date.
  obtain ⟨q, x, forced⟩ : ∃ q : ℝ, ∃ x : State, ∀ ψ, forcedValue g 0 t ψ a = q * ψ x := by
    cases h : forcedEndpoint g 0 t a with
    | none => exact ⟨0, a, fun ψ => by simp [forcedValue, h]⟩
    | some z => exact ⟨z.1, z.2, fun ψ => by simp [forcedValue, h]⟩
  obtain ⟨p, y, hp, coast⟩ : ∃ p : ℝ, ∃ y : State, p ∈ Icc (0 : ℝ) 1 ∧
      ∀ ψ, coastValue t ψ a = p * ψ y := by
    by_cases live : t ∈ (flowPrefix a).attained
    · exact ⟨_, _, ⟨(Real.exp_pos _).le, discount_le_one live⟩, fun ψ => coastValue_of_live ψ live⟩
    · exact ⟨0, a, ⟨le_rfl, zero_le_one⟩, fun ψ => by simp [coastValue_of_dead ψ live]⟩
  simp only [forced, coast, mul_one] at one bad ⊢
  have compare (ψ) (hψ : StableTest ψ) :
      abs (|q * ψ x - p * ψ y| - p * |ψ x - ψ y|) ≤ |q - p| := by
    rw [show p * |ψ x - ψ y| = |p * (ψ x - ψ y)| by rw [abs_mul, abs_of_nonneg hp.1]]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [show q * ψ x - p * ψ y - p * (ψ x - ψ y) = (q - p) * ψ x by ring,
      abs_mul, abs_of_nonneg (hψ.range x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hψ.range x).2
  have large : ε / 2 ≤ p * |φ x - φ y| := by
    linarith only [bad, one, (abs_sub_le_iff.mp (compare φ test)).1]
  have floor := large.trans (mul_le_of_le_one_right hp.1
    ((test.le_deficit x y).trans (min_le_left _ _)))
  refine ⟨x, y, ?_, fun ψ hψ => ?_⟩
  · rw [abs_sub_comm (φ x) (φ y)] at large
    exact large.trans ((mul_le_of_le_one_left (abs_nonneg _) hp.2).trans (test.le_deficit y x))
  · exact (mul_le_mul_of_nonneg_right floor (abs_nonneg _)).trans (by
      linarith only [(abs_sub_le_iff.mp (compare ψ hψ)).2])

/-- A separate threshold for each stable test implies a common threshold,
including for tests selected after seeing the endpoint. -/
theorem uniform_tests_of_individual {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → ℝ → State}
    (individual : ∀ φ, StableTest φ → ∀ r : ℝ, 0 < r →
      ∀ᶠ i in l, ∀ a : State, ∀ t : ℝ, 0 ≤ t →
        |forcedValue (g i) 0 t φ a - coastValue t φ a| < r)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ a : State, ∀ t : ℝ, 0 ≤ t → ∀ φ, StableTest φ →
      |forcedValue (g i) 0 t φ a - coastValue t φ a| < ε := by
  by_contra fail
  have half : 0 < ε / 2 := by positivity
  obtain ⟨s, hs, bad⟩ := frequently_iff_seq_forall.mp
    ((not_eventually.mp fail).and_eventually (individual _ stable_one _ half))
  have pairs (n : ℕ) : ∃ x y : State, ε / 2 ≤ deficit x y ∧ ∃ a : State, ∃ t : ℝ, 0 ≤ t ∧
      ∀ ψ, StableTest ψ → ε / 2 * |ψ x - ψ y| ≤
        |forcedValue (g (s n)) 0 t ψ a - coastValue t ψ a| +
        |forcedValue (g (s n)) 0 t (fun _ => 1) a - coastValue t (fun _ => 1) a| := by
    obtain ⟨miss, one⟩ := bad n
    push Not at miss
    obtain ⟨a, t, ht, φ, test, gap⟩ := miss
    obtain ⟨x, y, far, detect⟩ := bad_pair test (one a t ht) gap
    exact ⟨x, y, far, a, t, ht, detect⟩
  choose x y far pair using pairs
  obtain ⟨ψ, test, often⟩ := detect_pairs x y half far
  let r := ε / 2 * min 1 (ε / 2 / 4) / 2
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨n, gap, ok, one⟩ := (often.and_eventually (hs.eventually
    ((individual ψ test r hr).and (individual _ stable_one r hr)))).exists
  obtain ⟨a, t, ht, detect⟩ := pair n
  have bound := (mul_le_mul_of_nonneg_left gap half.le).trans (detect ψ test)
  have small := add_lt_add (ok a t ht) (one a t ht)
  unfold r at small
  linarith only [bound, small]

end
end APulso
