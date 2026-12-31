import Water.Labels

/-! Histories of the prescribed stretches, starting from the tie.
Use one cell as the depth unit. P lies above Q and their interface
is y units from the surface. Run a history from left to right. -/

namespace Water.Cube
open Labels
noncomputable section

def step (b : Branch) (y : ℝ) := 1 + stretch b 1 (y - 1)

def run (w : List Branch) (y : ℝ) := w.foldl (fun x b => step b x) y

/-- Read only the top cell at the end. Keep the whole interface
position between steps, including any P in the lower cell. -/
def upper (w : List Branch) := min 1 (run w 1)

def countM (w : List Branch) := w.countP fun b => match b with
  | .M => true
  | .E => false

def firstM (k e : ℕ) := List.replicate k Branch.M ++ List.replicate e Branch.E

theorem formulas (y : ℝ) :
    step .E y = min (3*y/2) (1+y/2) ∧
    step .M y = max (y/2) (3*y/2-1) := by
  simp only [step, stretch, min_def, max_def]
  split_ifs <;> constructor <;> linarith

/-- The integer update in performance/cube.ml. A cell spans h
units on the old ruler and 2h on the new one. -/
def advance (b : Branch) (h x : ℕ) :=
  match b with
  | .E => if x ≤ h then 3*x else x + 2*h
  | .M => if x ≤ h then x else 3*x - 2*h

theorem doubling (b : Branch) {h : ℕ} (hh : 0 < h) (x : ℕ) :
    2*(h:ℝ) * step b (x/h) = advance b h x := by
  have pos : (0:ℝ) < h := by exact_mod_cast hh
  by_cases le : x ≤ h
  · have small : (x:ℝ)/h ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast le)
    cases b
    · rw [(formulas _).1, min_eq_left (by linarith), advance, if_pos le]
      push_cast
      field_simp
    · rw [(formulas _).2, max_eq_left (by linarith), advance, if_pos le]
      field_simp
  · have large : 1 < (x:ℝ)/h := (one_lt_div pos).mpr (by exact_mod_cast not_le.mp le)
    cases b
    · rw [(formulas _).1, min_eq_right (by linarith), advance, if_neg le]
      push_cast
      field_simp
      ring
    · rw [(formulas _).2, max_eq_right (by linarith), advance, if_neg le,
        Nat.cast_sub (by omega)]
      push_cast
      field_simp

theorem stays {y : ℝ} (h : 0 ≤ y ∧ y ≤ 2) (w : List Branch) :
    0 ≤ run w y ∧ run w y ≤ 2 := by
  induction w generalizing y with
  | nil => exact h
  | cons b w ih =>
    apply ih
    cases b <;> simp only [formulas, min_def, max_def] <;>
      split_ifs <;> constructor <;> linarith

theorem upper_overlap (w : List Branch) :
    (amounts 1 (-1) (run w 1 - 1)).1 = upper w := by
  have h := stays (y := 1) (by norm_num) w
  simp only [amounts, Basin.overlap, upper, min_def, max_def]
  split_ifs <;> linarith

private theorem monotone (w : List Branch) : Monotone (run w) := by
  induction w with
  | nil => exact monotone_id
  | cons b w ih =>
    intro x y h
    apply ih
    change step b x ≤ step b y
    cases b
    · rw [(formulas x).1, (formulas y).1]
      exact min_le_min (by linarith) (by linarith)
    · rw [(formulas x).2, (formulas y).2]
      exact max_le_max (by linarith) (by linarith)

/-- Moving M before an adjacent E can only decrease the depth of P. -/
theorem interchange (y : ℝ) : step .E (step .M y) ≤ step .M (step .E y) := by
  simp only [formulas, min_def, max_def]
  split_ifs <;> linarith

/-- Pass the initial E through a whole block of M steps. -/
private theorem pass (k e : ℕ) (y : ℝ) :
    run (firstM k (e+1)) y ≤ run (firstM k e) (step .E y) := by
  induction k generalizing y with
  | zero => simp [firstM, List.replicate_succ, run]
  | succ k ih =>
    simp only [firstM, List.replicate_succ (n := k), List.cons_append]
    exact (ih (step .M y)).trans (monotone (firstM k e) (interchange y))

theorem sorted (w : List Branch) (y : ℝ) :
    run (firstM (countM w) (w.length - countM w)) y ≤ run w y := by
  induction w generalizing y with
  | nil => exact le_rfl
  | cons b w ih =>
    have enough : countM w ≤ w.length := List.countP_le_length
    cases b
    · have h : countM (.E :: w) = countM w := by simp [countM]
      rw [h, List.length_cons, Nat.succ_sub enough]
      exact (pass _ _ y).trans (ih (step .E y))
    · have h : countM (.M :: w) = countM w + 1 := by simp [countM]
      rw [h, List.length_cons, Nat.succ_sub_succ_eq_sub, firstM, List.replicate_succ]
      exact ih (step .M y)

/-- Starting at the tie, every M in the first block halves P. -/
private theorem shrink (k : ℕ) :
    run (List.replicate k .M) 1 = 1 / (2:ℝ)^k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ', run, List.foldl_append]
    change step .M (run (List.replicate k .M) 1) = _
    have h : 1 / (2:ℝ)^k ≤ 1 := by
      have bound : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      simpa using one_div_le_one_div_of_le (by norm_num) bound
    rw [ih, (formulas _).2, max_eq_left (by linarith), pow_succ, div_mul_eq_div_div]

/-- During a final block of E steps, once the upper cell fills it
stays full. This is why we can cap the geometric growth just once. -/
private theorem grow (e : ℕ) (y : ℝ) :
    min 1 (run (List.replicate e .E) y) = min 1 ((3/2)^e * y) := by
  induction e with
  | zero => simp [run]
  | succ e ih =>
    rw [List.replicate_succ', run, List.foldl_append]
    change min 1 (step .E (run (List.replicate e .E) y)) = _
    have cap (x : ℝ) : min 1 (3/2 * min 1 x) = min 1 (3/2 * x) := by
      simp only [min_def]
      split_ifs <;> linarith
    rw [pow_succ', mul_assoc, ← cap, ← ih, cap, (formulas _).1]
    simp only [min_def]
    split_ifs <;> linarith

theorem attained (k e : ℕ) :
    upper (firstM k e) = min 1 ((3:ℝ)^e / 2^(k+e)) := by
  rw [upper, firstM, run, List.foldl_append]
  change min 1 (run (List.replicate e .E) (run (List.replicate k .M) 1)) = _
  rw [shrink, grow, div_pow, pow_add]
  congr 1
  ring

theorem minimum {n k : ℕ} (hk : k ≤ n) :
    IsLeast {a : ℝ | ∃ w : List Branch, w.length = n ∧ countM w = k ∧ upper w = a}
      (min 1 ((3:ℝ)^(n-k) / 2^n)) := by
  constructor
  · refine ⟨firstM k (n-k), ?_, ?_, ?_⟩
    · simp [firstM, Nat.add_sub_of_le hk]
    · simp [firstM, countM, List.countP_replicate]
    · rw [attained, Nat.add_sub_of_le hk]
  · rintro _ ⟨w, rfl, rfl, rfl⟩
    have h := min_le_min_left (1:ℝ) (sorted w 1)
    rw [← upper, attained, Nat.add_sub_of_le hk] at h
    exact h

/-- On the final ruler, each cell contains 2^n units. -/
theorem numerator {n k : ℕ} (hk : k ≤ n) :
    IsLeast {a : ℝ | ∃ w : List Branch, w.length = n ∧ countM w = k ∧ 2^n * upper w = a}
      ((min (2^n) (3^(n-k)) : ℕ) : ℝ) := by
  obtain ⟨⟨u, hu, ku, value⟩, bound⟩ := minimum hk
  have scale : ((min (2^n) (3^(n-k)) : ℕ) : ℝ) = 2^n * min 1 ((3:ℝ)^(n-k) / 2^n) := by
    rw [Nat.cast_min, mul_min_of_nonneg _ _ (by positivity), mul_one,
      mul_div_cancel₀ _ (by positivity)]
    push_cast
    rfl
  rw [scale]
  refine ⟨⟨u, hu, ku, congrArg ((2:ℝ)^n * ·) value⟩, ?_⟩
  rintro _ ⟨w, hw, kw, rfl⟩
  exact mul_le_mul_of_nonneg_left (bound ⟨w, hw, kw, rfl⟩) (by positivity)

theorem full {n k : ℕ} (enough : 2^n ≤ 3^(n-k)) {w : List Branch}
    (len : w.length = n) (few : countM w ≤ k) : upper w = 1 := by
  have hk : countM w ≤ n := len ▸ (show countM w ≤ w.length from List.countP_le_length)
  have h : min 1 ((3:ℝ)^(n-countM w) / 2^n) ≤ upper w :=
    (minimum hk).2 ⟨w, len, rfl, rfl⟩
  have power : (2:ℕ)^n ≤ 3^(n-countM w) :=
    enough.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have filled : (1:ℝ) ≤ 3^(n-countM w) / 2^n :=
    (one_le_div (by positivity)).2 (by exact_mod_cast power)
  rw [min_eq_left filled] at h
  exact le_antisymm (min_le_left _ _) h

/-- For eight decisions, the first drop is possible at three M steps. -/
theorem eight :
    (∀ w : List Branch, w.length = 8 → countM w ≤ 2 → upper w = 1) ∧
    upper (firstM 3 5) = 243/256 := by
  constructor
  · exact fun _ => full (n := 8) (k := 2) (by decide)
  · norm_num [attained]

/-- A mask lists the zero-based positions carrying M. -/
def history (n : ℕ) (s : Finset ℕ) :=
  (List.range n).map fun i => if i ∈ s then Branch.M else Branch.E

private theorem count_history (n : ℕ) (s : Finset ℕ) :
    countM (history n s) ≤ s.card := by
  rw [countM, history, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  apply Finset.card_le_card
  intro i hi
  by_contra h
  simp [h] at hi

private theorem initial {k n : ℕ} (hk : k ≤ n) :
    history n (Finset.range k) = firstM k (n-k) := by
  apply List.ext_getElem
  · simp [history, firstM, Nat.add_sub_of_le hk]
  intro i _ _
  simp only [history, List.getElem_map, List.getElem_range, Finset.mem_range, firstM]
  by_cases h : i < k
  · rw [if_pos h, List.getElem_append_left (by simpa), List.getElem_replicate]
  · rw [if_neg h, List.getElem_append_right (by simpa using not_lt.mp h),
      List.getElem_replicate]

/-- Subset coefficient at s. The positions in t revert to E. -/
def coefficient (n : ℕ) (s : Finset ℕ) :=
  ∑ t ∈ s.powerset, (-1:ℝ)^t.card * upper (history n (s \ t))

/-- When every proper subset fills the cell, just the change at the
full mask survives after subtracting the constant reading one. -/
theorem boundary {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (prev : 2^n ≤ 3^(n-(s.card-1))) :
    coefficient n s = upper (history n s) - 1 := by
  have cancel : ∑ t ∈ s.powerset, (-1:ℝ)^t.card = 0 := by
    simpa [Finset.prod_const, hs.card_pos.ne'] using
      (Finset.prod_sub (fun _ => (1:ℝ)) (fun _ => 1) s).symm
  rw [coefficient, ← sub_zero (∑ t ∈ s.powerset, _), ← cancel, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ∅ (by simp)]
  · simp
  intro t ht ne
  have card : (s \ t).card ≤ s.card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)]
    exact Nat.sub_le_sub_left (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)) _
  rw [full prev (by simp [history]) ((count_history _ _).trans card), mul_one, sub_self]

/-- Every nonconstant interaction through order k vanishes. -/
theorem vanishes {n k : ℕ} (enough : 2^n ≤ 3^(n-k)) {s : Finset ℕ}
    (hs : s.Nonempty) (few : s.card ≤ k) : coefficient n s = 0 := by
  have prev : 2^n ≤ 3^(n-(s.card-1)) :=
    enough.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [boundary hs prev, full enough (by simp [history]) ((count_history _ _).trans few),
    sub_self]

/-- At the first order that can lower the reading, the initial
block of M steps has a strictly negative coefficient. -/
theorem onset {n k : ℕ} (hk : k ≤ n) (prev : 2^n ≤ 3^(n-(k-1))) (drop : 3^(n-k) < 2^n) :
    coefficient n (Finset.range k) = (3:ℝ)^(n-k) / 2^n - 1 ∧
    coefficient n (Finset.range k) < 0 := by
  have pos : 0 < k := Nat.pos_of_ne_zero (by intro h; subst k; exact drop.not_ge prev)
  have nonempty : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr pos⟩
  have small : (3:ℝ)^(n-k) / 2^n < 1 :=
    (div_lt_one (by positivity)).2 (by exact_mod_cast drop)
  rw [boundary nonempty (by simpa using prev), initial hk, attained, Nat.add_sub_of_le hk,
    min_eq_right small.le]
  exact ⟨rfl, sub_neg.mpr small⟩

theorem threshold {n k : ℕ} (hk : k ≤ n) :
    (∀ s ⊆ Finset.range n, s.Nonempty → s.card ≤ k → coefficient n s = 0) ↔
    2^n ≤ 3^(n-k) := by
  refine ⟨?_, fun h _ _ => vanishes h⟩
  induction k with
  | zero => exact fun _ => Nat.pow_le_pow_left (by decide) n
  | succ k ih =>
    intro silent
    have prev := ih (by omega) (fun s sub ne few => silent s sub ne (by omega))
    by_contra! drop
    have neg := (onset hk prev drop).2
    exact neg.ne (silent _ (Finset.range_mono hk)
      ⟨0, Finset.mem_range.mpr (by omega)⟩ (by simp))

end
end Water.Cube
