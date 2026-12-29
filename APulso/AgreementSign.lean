import APulso.AgreementCoast
import APulso.AgreementComparison

/-! Reversing a single shared sign under one prescription. The finite
solution uses just two levels on the positive x line after reflection.
Its difference from the other solution is supplied by the vertical
rows of an unforced coast. -/

namespace APulso.Agreement
open OddPair Real Set
noncomputable section

/-- Rotated coefficients of the vertical part on the positive x line. -/
def finiteRows : ℕ → ℝ → ℝ
  | 0 => fun t => exp (-t) / 2
  | 1 => fun t => (1+t) * exp (-2*t) / 8
  | _+2 => fun _ => 0

/-- The input is F cos x cos² y before rotation. Multiplication by i²
accounts for the negative sign at the second level. -/
def prescription : ℕ → ℝ → ℝ
  | 0 => fun t => (1+t) * exp (-3*t) / 16
  | 2 => fun t => -(1+t) * exp (-3*t) / 32
  | _ => fun _ => 0

theorem prescription_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < prescription 0 t ∧ 0 < -prescription 2 t := by
  simp only [prescription, neg_mul, neg_div, neg_neg]
  constructor <;> positivity

private theorem finite_cont (j : ℕ) : Continuous (finiteRows j) := by
  match j with
  | 0 | 1 | _+2 => simp only [finiteRows]; fun_prop

private theorem finite_bound (H : ℝ) :
    ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 H, |finiteRows j t| ≤ C := by
  refine ⟨1 + |H|, ?_⟩
  intro j t ht
  have ht₀ := ht.1
  have htH := ht.2.trans (le_abs_self _)
  match j with
  | 0 =>
    simp only [finiteRows, abs_of_pos (by positivity : 0 < exp (-t)/2)]
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ht₀), abs_nonneg H]
  | 1 =>
    simp only [finiteRows, abs_of_pos (by positivity : 0 < (1+t) * exp (-2*t)/8)]
    have le := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith : -2*t ≤ 0))
      (by positivity : 0 ≤ 1+t)
    linarith
  | _+2 => simp [finiteRows]; positivity

private theorem exp_twice (t : ℝ) : exp (-2*t) = exp (-t) ^ 2 := by
  rw [sq, ← exp_add]
  congr 1
  ring

private theorem exp_thrice (t : ℝ) : exp (-3*t) = exp (-t) ^ 3 := by
  rw [pow_succ, ← exp_twice, ← exp_add]
  congr 1
  ring

theorem finite_law (H : ℝ) : Rows finiteRows step prescription 0 H := by
  constructor
  · intro t _
    apply (((hasDerivAt_id' t).neg.exp.div_const 2).hasDerivWithinAt).congr_deriv
    simp only [finiteRows, prescription, step, exp_twice, exp_thrice, Pi.neg_apply]
    ring
  · intro j t _
    match j with
    | 0 =>
      have e := ((hasDerivAt_id' t).const_mul (-2)).exp
      apply (((((hasDerivAt_id' t).const_add 1).mul e).div_const 8).hasDerivWithinAt).congr_deriv
      simp only [rate, finiteRows, step, prescription, exp_twice]
      push_cast
      ring
    | 1 =>
      apply (hasDerivWithinAt_const t (Ici t) (0:ℝ)).congr_deriv
      simp only [finiteRows, step, prescription, exp_twice, exp_thrice]
      ring
    | j+2 =>
      apply (hasDerivWithinAt_const t (Ici t) (0:ℝ)).congr_deriv
      simp [finiteRows, prescription]

variable {H : ℝ} {a : ℕ → ℝ → ℝ}

/-- Keep every initial level except the centre, and reverse its sign. -/
structure SignChange (a : ℕ → ℝ → ℝ) (H : ℝ) : Prop where
  law : Rows a step prescription 0 H
  cont : ∀ j, ContinuousOn (a j) (Icc 0 H)
  bound : ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 H, |a j t| ≤ C
  center : a 0 0 = -finiteRows 0 0
  rest : ∀ j, a (j+1) 0 = finiteRows (j+1) 0

private theorem sub_bound {u v : ℕ → ℝ → ℝ}
    (hu : ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 H, |u j t| ≤ C)
    (hv : ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 H, |v j t| ≤ C) :
    ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 H, |(u-v) j t| ≤ C := by
  obtain ⟨B, hb⟩ := hu
  obtain ⟨C, hc⟩ := hv
  exact ⟨B+C, fun j t ht => (abs_sub _ _).trans (add_le_add (hb j t ht) (hc j t ht))⟩

/-- The common prescription drops out of the difference. Its initial
centre equals one, so the comparison is strict on every later level. -/
theorem SignChange.lt (h : SignChange a H) :
    ∀ j, ∀ t ∈ Ioc 0 H, a j t < finiteRows j t := by
  have eq := (finite_law H).sub h.law
  have pos : ∀ j, ∀ t ∈ Ioc 0 H, 0 < (finiteRows - a) j t := by
    refine all_positive le_rfl (fun j => (finite_cont j).continuousOn.sub (h.cont j))
      (sub_bound (finite_bound H) h.bound) ?_ ?_ ?_ ?_
    · simpa only [Pi.zero_apply, add_zero] using eq.head
    · simpa only [Pi.zero_apply, add_zero] using eq.tail
    · rw [Pi.sub_apply, Pi.sub_apply, h.center]
      norm_num [finiteRows]
    · intro j
      simp only [Pi.sub_apply, h.rest, sub_self]
  exact fun j t ht => sub_pos.mp (pos j t ht)

/-- In particular every odd level from three onwards now differs
from its half turn at every positive date up to and including H. -/
theorem SignChange.negative (h : SignChange a H) :
    ∀ j, ∀ t ∈ Ioc 0 H, a (j+2) t < 0 :=
  fun j t ht => h.lt (j+2) t ht

/-- An actual unforced coast supplies the correction. The resulting
vertical rows satisfy exactly the same equations as the finite example. -/
theorem sign_change_exists (hH : 0 ≤ H) :
    ∃ u : ℝ → Toromi.SuccessorProcedure.State, u 0 = start 2 1 ∧
      Arc u (fun _ => 0) 0 H ∧ SignChange (finiteRows - rotated 1 u) H := by
  obtain ⟨u, hi, hu⟩ := exists_coast 2 1 hH
  have coast : Rows (rotated 1 u) step 0 0 H := by
    constructor
    · simpa only [Pi.zero_apply, add_zero] using center_law hu hi
    · simpa only [Pi.zero_apply, add_zero] using rotated_law (.inl rfl) hu hi
  refine ⟨u, hi, hu, ?_, fun j =>
    (finite_cont j).continuousOn.sub (rotated_cont hu hi j),
    sub_bound (finite_bound H) (rotated_bound (.inl rfl) hu hi), ?_, ?_⟩
  · simpa only [sub_zero] using (finite_law H).sub_inputs coast
  · norm_num [initial hi, finiteRows]
  · intro j
    simp [initial hi]

end
end APulso.Agreement
