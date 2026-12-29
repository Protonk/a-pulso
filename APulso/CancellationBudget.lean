import APulso.CancellationCoast

/-! The cost of cancelling one more derivative. The cap applies to a
finite set of rows at the point of comparison. It puts no bound on the
other rows or on the earlier motion needed to attain the prescribed values. -/

namespace APulso.Agreement
open OddPair Real Set
noncomputable section

variable {s H t M A R : ℝ} {m : ℕ} {a : ℕ → ℝ → ℝ}

private theorem delay_le (ht : 0 ≤ t) (hm : 2 ≤ m) (j : ℕ) (hj : j ≤ m) :
    delay j t ≤ delay m t := by
  have mono : Monotone (fun i => delay (i+1) t) := by
    apply monotone_nat_of_le_succ
    intro i
    change delay (i+1) t ≤ delay (i+2) t
    rw [delay_next]
    have p := (delay_posExp (i+1)).nonneg t
    have q := (delay_posExp (i+1)).diff.1.nonneg t
    have e : 1 ≤ 4 * exp t := by linarith only [one_le_exp_iff.mpr ht]
    have sq : 1 ≤ ((i:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
    exact (le_mul_of_one_le_left p sq).trans ((le_add_of_nonneg_left q).trans
      ((le_mul_of_one_le_left (by positivity) e).trans
        (le_add_of_nonneg_left ((delay_posExp i).nonneg t))))
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  cases j with
  | zero => simpa using mono (show 1 ≤ n by omega)
  | succ j => exact mono (show j ≤ n by omega)

/-- From row two onwards the last required value is the largest. -/
theorem delay_cap_iff (ht : 0 ≤ t) (hm : 2 ≤ m) :
    (∀ j ≤ m, delay j t * |A| ≤ M) ↔ delay m t * |A| ≤ M :=
  ⟨fun h => h m le_rfl, fun h j hj =>
    (mul_le_mul_of_nonneg_right (delay_le ht hm j hj) (abs_nonneg A)).trans h⟩

private theorem delay_abs (j : ℕ) (t A : ℝ) : |delay j t * A| = delay j t * |A| := by
  rw [abs_mul, abs_of_nonneg ((delay_posExp j).nonneg t)]

/-- The unavoidable part of the next derivative depends only on the
cap on the next row, once the preceding orders vanish. -/
theorem Rows.delay_floor (h : Rows a step 0 s H) (ht : t ∈ Ico s H)
    (quiet : ∀ k < m, jet k (reversed a 1) t = 0)
    (cap : |reversed a (m+1) t| ≤ M) :
    step t ^ m * max 0 (delay (m+1) t * |a 0 t| - M) ≤ |jet m (reversed a 1) t| := by
  have p : 0 < step t ^ m := by unfold step; positivity
  rw [h.delay_rate m ht quiet, abs_mul, abs_of_pos p, ← delay_abs, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) ((sub_le_sub_left cap _).trans
    (abs_sub_abs_le_abs_sub _ _))) p.le

/-- The entire interval of signed derivatives allowed by a cap through
the next row. Both endpoints and every intermediate value occur on
unforced arcs, even at an interior point. -/
theorem coast_rate_iff (ht : t ∈ Ico 0 H) :
    (∃ a, OnCoast a (m+1) H ∧ a 0 t = A ∧
      (∀ k < m, jet k (reversed a 1) t = 0) ∧
      (∀ j ≤ m+1, |reversed a j t| ≤ M) ∧ jet m (reversed a 1) t = R) ↔
    (∀ j ≤ m, delay j t * |A| ≤ M) ∧
      |R + step t ^ m * (delay (m+1) t * A)| ≤ step t ^ m * M := by
  have p : 0 < step t ^ m := by unfold step; positivity
  constructor
  · rintro ⟨a,h,ha,q,cap,rfl⟩
    constructor
    · intro j hj
      have v := cap j (by omega)
      rwa [(h.law.delay_iff m ht).mp q j hj, ha, delay_abs] at v
    · rw [h.law.delay_rate m ht q, ha, mul_sub, sub_add_cancel, abs_mul, abs_of_pos p]
      exact mul_le_mul_of_nonneg_left (cap _ le_rfl) p.le
  rintro ⟨lo,next⟩
  let b := (R + step t ^ m * (delay (m+1) t * A)) / step t ^ m
  obtain ⟨a,h,ha,q,high⟩ := coast_delay m A b ht
  refine ⟨a,h,ha,q,?_,?_⟩
  · intro j hj
    rcases lt_or_eq_of_le hj with lt | rfl
    · have jm : j ≤ m := by omega
      rw [(h.law.delay_iff m ht).mp q j jm, ha, delay_abs]
      exact lo j jm
    rw [high]
    unfold b
    rw [abs_div, abs_of_pos p, div_le_iff₀ p, mul_comm M]
    exact next
  rw [h.law.delay_rate m ht q, high, ha, mul_sub]
  unfold b
  rw [mul_div_cancel₀ _ p.ne', add_sub_cancel_right]

private theorem closest (x : ℝ) (hM : 0 ≤ M) :
    ∃ b : ℝ, |b| ≤ M ∧ |b-x| = max 0 (|x|-M) := by
  rcases le_or_gt |x| M with fit|large
  · exact ⟨x,fit, by rw [sub_self,abs_zero,max_eq_left (sub_nonpos.mpr fit)]⟩
  rw [max_eq_right (sub_nonneg.mpr large.le)]
  rcases le_total 0 x with pos|neg
  · rw [abs_of_nonneg pos] at large ⊢
    exact ⟨M,(abs_of_nonneg hM).le,by rw [abs_of_nonpos (sub_nonpos.mpr large.le), neg_sub]⟩
  · rw [abs_of_nonpos neg] at large ⊢
    exact ⟨-M,by simp [abs_of_nonneg hM],by rw [abs_of_nonneg (by linarith)]; ring⟩

/-- The closest allowed next row realizes the lower bound. Only the
prefix required by the preceding cancellations has to fit. -/
theorem coast_minimum (ht : t ∈ Ico 0 H) (lo : ∀ j ≤ m, delay j t * |A| ≤ M) :
    ∃ a, OnCoast a (m+1) H ∧ a 0 t = A ∧
      (∀ k < m, jet k (reversed a 1) t = 0) ∧
      (∀ j ≤ m+1, |reversed a j t| ≤ M) ∧
      |jet m (reversed a 1) t| = step t ^ m * max 0 (delay (m+1) t * |A| - M) := by
  have hM : 0 ≤ M := (abs_nonneg A).trans (by simpa using lo 0 (Nat.zero_le m))
  have p : 0 < step t ^ m := by unfold step; positivity
  obtain ⟨b,cap,eq⟩ := closest (delay (m+1) t * A) hM
  let r := step t ^ m * (b - delay (m+1) t * A)
  have fit : |r + step t ^ m * (delay (m+1) t * A)| ≤ step t ^ m * M := by
    unfold r
    rw [mul_sub, sub_add_cancel, abs_mul, abs_of_pos p]
    exact mul_le_mul_of_nonneg_left cap p.le
  obtain ⟨a,h,ha,q,v,e⟩ := (coast_rate_iff ht).mpr ⟨lo,fit⟩
  refine ⟨a,h,ha,q,v,?_⟩
  rw [e]
  unfold r
  rw [abs_mul, abs_of_pos p, eq, delay_abs]

end
end APulso.Agreement
