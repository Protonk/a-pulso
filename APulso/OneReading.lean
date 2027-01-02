import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single real reading of equally spaced binary choices. Expanding
at one gives integer coefficients and an explicit accuracy for deciding
the entire roster before the reader is asked for any particular name. -/

namespace APulso.OneReading
open Finset
noncomputable section

variable {m : ℕ} {q : ℝ}

/-- The part of the reading that depends on who rang. -/
def reading (q : ℝ) (bits : Fin m → Bool) : ℝ :=
  ∑ i, if bits i then q ^ i.val else 0

private def digit (bit : Bool) : ℤ := if bit then 1 else 0

/-- Coefficient of (q - 1)^k in the difference of two readings. -/
private def coeff (a b : Fin m → Bool) (k : ℕ) : ℤ :=
  ∑ i, (digit (a i) - digit (b i)) * (i.val.choose k : ℤ)

private theorem row (i : Fin m) (z : ℝ) :
    ∑ k ∈ range m, (i.val.choose k : ℝ) * z ^ k = (z + 1) ^ i.val := by
  rw [add_pow]
  refine (sum_subset (range_mono i.isLt) ?_).symm.trans ?_
  · intro k _ hk
    have lt : i.val < k := Nat.not_lt.mp (mt mem_range.mpr hk)
    simp [Nat.choose_eq_zero_of_lt lt]
  · exact sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm]

private theorem expansion (a b : Fin m → Bool) (q : ℝ) :
    reading q a - reading q b = ∑ k ∈ range m, (coeff a b k : ℝ) * (q-1) ^ k := by
  unfold reading coeff
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← mul_sum, row i, sub_add_cancel]
  cases ha : a i <;> cases hb : b i <;> simp [digit]

private theorem mass (a b : Fin m → Bool) :
    ∑ k ∈ range m, |(coeff a b k : ℝ)| ≤ 2 ^ m := by
  calc
    _ ≤ ∑ k ∈ range m, ∑ i : Fin m, (i.val.choose k : ℝ) * (1:ℝ) ^ k := by
      refine sum_le_sum fun k _ => ?_
      simp only [coeff, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (i.val.choose k) : (0:ℝ) ≤ _), one_pow, mul_one]
      have e : |((digit (a i) - digit (b i) : ℤ) : ℝ)| ≤ 1 := by
        cases ha : a i <;> cases hb : b i <;> norm_num [digit]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) e
    _ = ∑ i : Fin m, (2:ℝ) ^ i.val := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [row i, one_add_one_eq_two]
    _ ≤ 2 ^ m := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℝ) ^ i)]
      clear a b
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, pow_succ]
        linarith

private theorem nonzero {a b : Fin m → Bool} (ne : a ≠ b) :
    ∃ k ∈ range m, coeff a b k ≠ 0 := by
  have some : (univ.filter fun i => a i ≠ b i).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,last⟩ := exists_max_image _ Fin.val some
  refine ⟨i.val,mem_range.mpr i.isLt,?_⟩
  unfold coeff
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · have diff := (mem_filter.mp hi).2
    cases ha : a i <;> cases hb : b i <;> simp_all [digit]
  · intro j hj ji
    by_cases equal : a j = b j
    · simp [equal]
    · have lt : j.val < i.val :=
        lt_of_le_of_ne (last j (mem_filter.mpr ⟨hj,equal⟩)) (fun e => ji (Fin.ext e))
      simp [Nat.choose_eq_zero_of_lt lt]

/-- The first nonzero integer coefficient wins. Every later power
brings at least one more factor of 1 - q. -/
theorem gap (hq : 0 < q) (lt : q < 1) (small : 1-q < 1 / 2^(m+1))
    {a b : Fin m → Bool} (ne : a ≠ b) :
    (1-q)^(m-1) / 2 < |reading q a - reading q b| := by
  let term (k : ℕ) := (coeff a b k : ℝ) * (q-1)^k
  have pos := sub_pos.mpr lt
  have unit : 1-q ≤ 1 := by linarith
  have size (k : ℕ) : |term k| = |(coeff a b k : ℝ)| * (1-q)^k := by
    unfold term
    rw [abs_mul, abs_pow, abs_sub_comm, abs_of_pos pos]
  have some : ((range m).filter fun k => coeff a b k ≠ 0).Nonempty := by
    obtain ⟨k,hk,nz⟩ := nonzero ne
    exact ⟨k,mem_filter.mpr ⟨hk,nz⟩⟩
  obtain ⟨r,hr,first⟩ := exists_min_image _ id some
  obtain ⟨rm,nz⟩ := mem_filter.mp hr
  have head : (1-q)^r ≤ |term r| := by
    have one : (1:ℝ) ≤ |(coeff a b r : ℝ)| := by exact_mod_cast Int.one_le_abs nz
    rw [size]
    exact le_mul_of_one_le_left (by positivity) one
  have tail : |∑ k ∈ (range m).erase r, term k| < (1-q)^r / 2 := by
    calc
      _ ≤ ∑ k ∈ (range m).erase r, |term k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (range m).erase r, |(coeff a b k : ℝ)| * (1-q)^(r+1) := by
        refine sum_le_sum fun k hk => ?_
        rw [size]
        by_cases zero : coeff a b k = 0
        · simp [zero]
        · obtain ⟨ne,mem⟩ := mem_erase.mp hk
          have rk : r < k := lt_of_le_of_ne (first k (mem_filter.mpr ⟨mem,zero⟩)) ne.symm
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le unit rk) (abs_nonneg _)
      _ ≤ ∑ k ∈ range m, |(coeff a b k : ℝ)| * (1-q)^(r+1) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 2^m * (1-q)^(r+1) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (mass a b) (by positivity)
      _ < (1-q)^r / 2 := by
        have h := (lt_div_iff₀ (by positivity)).mp small
        rw [pow_succ] at h ⊢
        linarith only [mul_lt_mul_of_pos_left h (pow_pos pos r)]
  have weak := pow_le_pow_of_le_one pos.le unit (Nat.le_sub_one_of_lt (mem_range.mp rm))
  have compare := abs_sub (∑ k ∈ range m, term k) (∑ k ∈ (range m).erase r, term k)
  have rem : (∑ k ∈ range m, term k) - (∑ k ∈ (range m).erase r, term k) = term r := by
    rw [← sum_erase_add _ term rm, add_sub_cancel_left]
  rw [rem] at compare
  rw [expansion]
  change (1-q)^(m-1) / 2 < |∑ k ∈ range m, term k|
  linarith only [weak, head, tail, compare]

/-- All rosters are separated for the same choice of q. -/
theorem injective (hq : 0 < q) (lt : q < 1) (small : 1-q < 1 / 2^(m+1)) :
    Function.Injective (reading (m := m) q) := by
  intro a b eq
  by_contra ne
  have h := gap hq lt small ne
  rw [eq, sub_self, abs_zero] at h
  exact (not_lt_of_ge (by have := sub_pos.mpr lt; positivity)) h

/-- A sufficient spacing for the heat multiplier of a wave of squared
frequency five. The spacing is the duration of one slot. -/
theorem heat_injective {d : ℝ} (pos : 0 < d) (short : 5*d < 1 / 2^(m+1)) :
    Function.Injective (reading (m := m) (Real.exp (-5*d))) := by
  apply injective (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))
  linarith only [short, Real.add_one_le_exp (-5*d)]

/-- Look up the closest entry in the finite table. The result below
allows errors in both the table and the observation. -/
def closest (table : (Fin m → Bool) → ℝ) (y : ℝ) : Fin m → Bool :=
  (exists_min_image univ (fun a => |table a - y|) univ_nonempty).choose

/-- The public offset and nonzero multiplier put the reading in the
units of the log reply. Any nearest entry recovers the entire roster
if the error in one table entry plus the measurement error fits. -/
theorem decode (hq : 0 < q) (lt : q < 1) (small : 1-q < 1 / 2^(m+1))
    {offset scale y ε η : ℝ} (nz : scale ≠ 0)
    {table : (Fin m → Bool) → ℝ} {a : Fin m → Bool}
    (known : ∀ b, |table b - (offset + scale * reading q b)| ≤ η)
    (seen : |y - (offset + scale * reading q a)| ≤ ε)
    (budget : ε + η ≤ |scale| * (1-q)^(m-1) / 4) :
    closest table y = a := by
  let b := closest table y
  have near : |table b - y| ≤ |table a - y| :=
    (exists_min_image univ (fun c => |table c - y|) univ_nonempty).choose_spec.2 a (mem_univ a)
  by_contra ne
  have apart := mul_lt_mul_of_pos_left (gap hq lt small (show b ≠ a from ne)) (abs_pos.mpr nz)
  rw [← abs_mul, mul_sub] at apart
  have first : |table a - y| ≤ η + ε := by
    rw [← sub_sub_sub_cancel_right (table a) y (offset + scale * reading q a)]
    exact (abs_sub _ _).trans (add_le_add (known a) seen)
  have second : |scale * reading q b - scale * reading q a| ≤ η + |table b - y| + ε := by
    have h := abs_le.mp (known b)
    have k := abs_le.mp (le_refl |table b - y|)
    have e := abs_le.mp seen
    rw [abs_le]
    constructor <;> linarith only [h, k, e]
  linarith only [apart, first, second, near, budget]

/-- A writer who must answer a name supplied only after the message is
fixed needs at least one possible message for each roster. -/
theorem messages {M : Type*} [Fintype M] (send : (Fin m → Bool) → M)
    (answer : M → Fin m → Bool) (correct : ∀ a i, answer (send a) i = a i) :
    2 ^ m ≤ Fintype.card M := by
  have inj : Function.Injective send := by
    intro a b same
    funext i
    rw [← correct a i, same, correct]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

theorem bits {n : ℕ} (send : (Fin m → Bool) → Fin n → Bool)
    (answer : (Fin n → Bool) → Fin m → Bool) (correct : ∀ a i, answer (send a) i = a i) :
    m ≤ n := by
  apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2:ℕ))).mp
  simpa [Fintype.card_fun] using messages send answer correct

end
end APulso.OneReading
