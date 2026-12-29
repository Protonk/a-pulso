import APulso.CancellationCoast
import APulso.CancellationBound
import APulso.CancellationSign

/-! A bounded line cannot hide a nonzero value behind infinitely many
vanishing derivatives of its first odd row. The order need not be
bounded across different lines. -/

namespace APulso.Agreement
open OddPair Real Set Filter
open scoped Topology
noncomputable section

variable {a : ℕ → ℝ → ℝ} {s H t : ℝ}

/-- At order k+1 the multiplying factor for the central value retains
exactly one power of the shear in the factorial bounds. -/
theorem central_factor (k : ℕ) (t : ℝ) :
    let L := (k.factorial : ℝ) * ((k+3).factorial : ℝ) / 6
    step t * L ≤ step t ^ (k+1) * delay (k+2) t ∧
      step t ^ (k+1) * delay (k+2) t ≤ step t * L * exp (5 * step t ^ 2 / 144) := by
  have hd : 0 < step t := by unfold step; positivity
  have inv : step t * (4 * exp t) = 1 := by
    rw [step,exp_neg]
    field_simp
  have cancel : step t ^ (k+1) * (leading 0 k * (4 * exp t)^k) = step t * leading 0 k := by
    rw [pow_succ]
    have eq : step t ^ k * (4 * exp t)^k = 1 := by rw [← mul_pow,inv,one_pow]
    linear_combination step t * leading 0 k * eq
  have scale : 5/(144*(4*exp t)^2) = 5 * step t ^ 2 / 144 := by
    rw [step,exp_neg]
    field_simp
  obtain ⟨lo,hi⟩ := growth 0 k t
  have lower := mul_le_mul_of_nonneg_left lo (pow_nonneg hd.le (k+1))
  have upper := mul_le_mul_of_nonneg_left hi (pow_nonneg hd.le (k+1))
  rw [cancel, leading_zero] at lower
  rw [← mul_assoc _ _ (exp _), cancel, leading_zero, scale] at upper
  exact ⟨lower,upper⟩

private theorem even_floor (r : ℕ) (t : ℝ) : 1 ≤ delay (2*r) t := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [mul_add,mul_one,delay_next]
    have h := (delay_posExp (2*k+1)).nonneg t
    have g := (delay_posExp (2*k+1)).diff.1.nonneg t
    exact ih.trans (le_add_of_nonneg_right (by positivity))

/-- A fixed positive reciprocal shear always gives unbounded required
coefficients. This uses only the even floor and one outward step. -/
theorem delay_unbounded (t M : ℝ) : ∃ j, M < delay j t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (M / (4 * exp t))
  have e : M < 4 * exp t * k := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hk
  refine ⟨2*k+1+2,e.trans_le ?_⟩
  rw [delay_next]
  refine le_trans ?_ (le_add_of_nonneg_left ((delay_posExp _).nonneg t))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (le_add_of_nonneg_left ((delay_posExp _).diff.1.nonneg t))
  have h : 1 ≤ delay (2*k+1+1) t := by
    convert even_floor (k+1) t using 2
    ring
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) h)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Every order vanishes at the first odd row precisely for a zero
line. Only a bound at the point itself is required. -/
theorem Rows.flat_iff (h : Rows a step 0 s H) (ht : t ∈ Ico s H)
    (bd : ∃ M : ℝ, ∀ j, |a j t| ≤ M) :
    (∀ k, jet k (reversed a 1) t = 0) ↔ ∀ j, a j t = 0 := by
  constructor
  · intro flat
    have eq (j) := (h.delay_iff j ht).mp (fun k _ => flat k) j le_rfl
    have amp (j) : |a j t| = delay j t * |a 0 t| := by
      rw [← abs_reversed, eq, abs_mul, abs_of_nonneg ((delay_posExp j).nonneg t)]
    have center : a 0 t = 0 := by
      by_contra ne
      obtain ⟨M,cap⟩ := bd
      obtain ⟨j,large⟩ := delay_unbounded t (M / |a 0 t|)
      rw [div_lt_iff₀ (abs_pos.mpr ne),← amp] at large
      exact (cap j).not_gt large
    intro j
    exact abs_eq_zero.mp (by rw [amp,center,abs_zero,mul_zero])
  intro vanish k
  refine (h.delay_iff (k+1) ht).mpr ?_ k (Nat.lt_succ_self k)
  intro j _
  simp [reversed,vanish]

/-- In particular any nonzero bounded line has a first surviving
order, and it fixes the sign of a₁ in the original rotation. -/
theorem Rows.first_sign (h : Rows a step 0 s H) (ht : t ∈ Ico s H)
    (ca : ∀ j, ContinuousOn (a j) (Ico s H))
    (bd : ∃ M : ℝ, ∀ j, |a j t| ≤ M) (nz : ∃ j, a j t ≠ 0) :
    ∃ m, (∀ k < m, jet k (a 1) t = 0) ∧ jet m (a 1) t ≠ 0 ∧
      ∀ᶠ x in 𝓝[>] t, 0 < jet m (a 1) t * a 1 x := by
  classical
  have live : ∃ k, jet k (reversed a 1) t ≠ 0 := by
    by_contra! silent
    obtain ⟨j,hj⟩ := nz
    exact hj ((h.flat_iff ht bd).mp silent j)
  let m := Nat.find live
  have first : ∀ k < m, jet k (reversed a 1) t = 0 := fun k hk =>
    not_ne_iff.mp (Nat.find_min live hk)
  have hit : jet m (reversed a 1) t ≠ 0 := Nat.find_spec live
  have pos := right_sign (g := fun k => jet k (reversed a 1)) ht
    (fun k _ => h.delay_jet_cont ca k) (fun k _ _ hx => h.delay_jet k hx) first hit
  refine ⟨m,by simpa using first,by simpa using hit,?_⟩
  filter_upwards [pos] with x hx
  simpa using hx 0 (Nat.zero_le m)

/-- Accumulation on the right alone suffices. -/
theorem Rows.zero_of_returns (h : Rows a step 0 s H) (ht : t ∈ Ico s H)
    (ca : ∀ j, ContinuousOn (a j) (Ico s H))
    (bd : ∃ M : ℝ, ∀ j, |a j t| ≤ M)
    (zeros : ∃ᶠ x in 𝓝[>] t, a 1 x = 0) : ∀ j, a j t = 0 := by
  apply (h.flat_iff ht bd).mp
  exact zero_of_frequent (g := fun k => jet k (reversed a 1)) ht
    (h.delay_jet_cont ca) (fun k _ hx => h.delay_jet k hx) (by simpa using zeros)

end
end APulso.Agreement
