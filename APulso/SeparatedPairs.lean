import APulso.Intrinsic

namespace APulso
open Filter Set

/-- One bounded test witnesses a persistent gap along infinitely many pairs. -/
theorem separatedPairs {α : Type*} (d : α → α → ℝ) (zero : ∀ a, d a a = 0)
    (symm : ∀ a b, d a b = d b a) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (x y : ℕ → α) {δ : ℝ} (hδ : 0 < δ) (gap : ∀ n, δ ≤ d (x n) (y n)) :
    ∃ f : α → ℝ, (∀ a, f a ∈ Icc (0 : ℝ) 1) ∧ (∀ a b, |f a - f b| ≤ d a b) ∧
      ∃ᶠ n in atTop, min 1 (δ / 4) ≤ |f (x n) - f (y n)| := by
  have pos (a b : α) : 0 ≤ d a b := by
    linarith [zero a, symm a b, tri a b a]
  have cross : ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      ∀ i j, δ / 4 ≤ d (x (s i)) (y (s j)) := by
    by_cases h : ∃ a, ∃ᶠ n in atTop, d a (x n) < δ / 4 ∨ d a (y n) < δ / 4
    · obtain ⟨a, ha⟩ := h
      rcases frequently_or_distrib.mp ha with hx | hy
      · obtain ⟨s, hs, near⟩ := frequently_iff_seq_forall.mp hx
        refine ⟨s, hs, fun i j => ?_⟩
        linarith [near i, near j, gap (s j), tri (x (s j)) a (y (s j)),
          symm a (x (s j)), tri a (x (s i)) (y (s j))]
      · obtain ⟨s, hs, near⟩ := frequently_iff_seq_forall.mp hy
        refine ⟨s, hs, fun i j => ?_⟩
        linarith [near i, near j, gap (s i), tri (x (s i)) a (y (s i)),
          symm a (y (s j)), tri (x (s i)) (y (s j)) a]
    push Not at h
    let R := fun i j => i < j ∧ δ / 4 ≤ d (x i) (y j) ∧ δ / 4 ≤ d (x j) (y i)
    have extend (S : Finset ℕ) (_ : ∀ i ∈ S, True) : ∃ j, True ∧ ∀ i ∈ S, R i j := by
      have ev : ∀ᶠ j in atTop, ∀ i ∈ S, R i j := by
        refine (eventually_all_finset S).mpr fun i _ => ?_
        filter_upwards [eventually_gt_atTop i, h (x i), h (y i)] with j hij hx hy
        exact ⟨hij, hx.2, (symm (y i) (x j)) ▸ hy.1⟩
      exact ⟨_, trivial, ev.exists.choose_spec⟩
    obtain ⟨s, _, sep⟩ := exists_seq_of_forall_finset_exists (fun _ => True) R extend
    have inc : StrictMono s := fun i j hij => (sep i j hij).1
    refine ⟨s, inc.tendsto_atTop, fun i j => ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (sep i j hij).2.1
    · linarith [gap (s i)]
    · exact (sep j i hji).2.2
  obtain ⟨s, hs, sep⟩ := cross
  let D := fun a => ⨅ i, d a (x (s i))
  have low (a) : 0 ≤ D a := le_ciInf fun i => pos _ _
  have upper (a i) : D a ≤ d a (x (s i)) :=
    ciInf_le (show BddBelow (range fun j => d a (x (s j))) from
      ⟨0, by rintro _ ⟨j, rfl⟩; exact pos _ _⟩) i
  have lip (a b) : min 1 (D a) - min 1 (D b) ≤ d a b := by
    have h : D a - d a b ≤ D b := le_ciInf fun i => by
      linarith [upper a i, tri a b (x (s i))]
    rcases le_total 1 (D b) with hb | hb
    · rw [min_eq_left hb]
      linarith [min_le_left (1 : ℝ) (D a), pos a b]
    · rw [min_eq_right hb]
      linarith [min_le_right (1 : ℝ) (D a)]
  refine ⟨fun a => min 1 (D a), fun a => ⟨le_min zero_le_one (low a), min_le_left _ _⟩,
    fun a b => abs_sub_le_iff.mpr ⟨lip a b, by rw [symm]; exact lip b a⟩, ?_⟩
  refine frequently_iff_seq_forall.mpr ⟨s, hs, fun i => ?_⟩
  have hy : δ / 4 ≤ D (y (s i)) := le_ciInf fun j => by rw [symm]; exact sep j i
  have hx := upper (x (s i)) i
  rw [zero] at hx
  exact le_trans (min_le_min_left 1 hy) (by
    linarith [min_le_right (1 : ℝ) (D (x (s i))),
      neg_le_abs (min 1 (D (x (s i))) - min 1 (D (y (s i))))])

end APulso
