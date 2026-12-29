import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! No real sequence annihilating all polynomials can have a nonzero
coefficient followed by an eventually one-sided tail. The conclusion
concerns the signed sums at each rate after grouping. -/

namespace APulso.SignMoments
open Polynomial Finset

def Vanishes (c : ℕ → ℝ) : Prop :=
  ∀ P : ℝ[X], HasSum (fun n : ℕ => P.eval (n : ℝ) * c n) 0

variable {c : ℕ → ℝ} {k : ℕ}

theorem of_powers (h : ∀ j : ℕ, HasSum (fun n : ℕ => (n : ℝ)^j * c n) 0) :
    Vanishes c := by
  intro P
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [eval_add, add_mul, add_zero] using hp.add hq
  | monomial j a => simpa only [eval_monomial, mul_assoc, mul_zero] using (h j).mul_left a

/-- A fixed polynomial weight can remove any finite list of rates. -/
theorem Vanishes.reweight (h : Vanishes c) (Q : ℝ[X]) :
    Vanishes (fun n => Q.eval (n : ℝ) * c n) := by
  intro P
  simpa only [eval_mul, mul_assoc] using h (P * Q)

/-- Combine contributions with a common rate before testing signs. -/
theorem grouped {ι : Type*} (rate : ι → ℕ) (x : ι → ℝ)
    (h : ∀ j : ℕ, HasSum (fun i => (rate i : ℝ)^j * x i) 0) :
    Vanishes (fun n => ∑' i : rate ⁻¹' {n}, x i) := by
  apply of_powers
  intro j
  apply ((h j).tsum_fiberwise rate).congr_fun
  intro n
  rw [← tsum_mul_left]
  exact tsum_congr fun i => by rw [show rate i = n from i.property]

/-- Mixed moments retain the two input lengths separately. -/
def Mixed {ι : Type*} (a b : ι → ℕ) (x : ι → ℝ) : Prop :=
  ∀ i j : ℕ, HasSum (fun p => (a p : ℝ)^i * (b p : ℝ)^j * x p) 0

variable {ι : Type*} {a b : ι → ℕ} {x : ι → ℝ}

/-- Evaluate the outer variable at b and the inner variable at a.
For unordered pairs, choose a weight symmetric in the two lengths. -/
theorem Mixed.reweight (h : Mixed a b x) (Q : (ℝ[X])[X]) :
    Mixed a b (fun p => (Q.eval (C (b p : ℝ))).eval (a p : ℝ) * x p) := by
  intro i j
  induction Q using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [eval_add, add_mul, mul_add, add_zero] using hp.add hq
  | monomial n R =>
    induction R using Polynomial.induction_on' with
    | add P Q hp hq =>
      simpa only [eval_monomial, eval_mul, eval_add, add_mul, mul_add, add_zero] using hp.add hq
    | monomial m z =>
      have zero := (h (i+m) (j+n)).mul_left z
      rw [mul_zero] at zero
      apply zero.congr_fun
      intro p
      simp only [eval_monomial, eval_mul, eval_pow, eval_C, pow_add, mul_assoc,
        mul_left_comm, mul_comm]

/-- Regroup ordered mixed moments by total rate. -/
theorem Mixed.grouped (h : Mixed a b x) :
    Vanishes (fun n => ∑' p : (fun t => a t + b t) ⁻¹' {n}, x p) := by
  apply SignMoments.grouped
  suffices all : ∀ m i j : ℕ, HasSum
      (fun p => ((a p + b p : ℕ) : ℝ)^m * ((a p : ℝ)^i * (b p : ℝ)^j * x p)) 0 by
    intro m
    simpa only [pow_zero, one_mul] using all m 0 0
  intro m
  induction m with
  | zero =>
    intro i j
    simpa only [pow_zero, one_mul] using h i j
  | succ m ih =>
    intro i j
    have zero := (ih (i+1) j).add (ih i (j+1))
    rw [add_zero] at zero
    apply zero.congr_fun
    intro p
    simp only [pow_succ, Nat.cast_add, add_mul, mul_add]
    congr 1 <;> ac_rfl

/-- Square the polynomial cutting out all indices through N except k.
If the tail never opposed the sign at k, the weighted sum would have
a strictly positive term and no negative one. -/
theorem Vanishes.opposite (h : Vanishes c) (hk : c k ≠ 0) (N : ℕ) :
    ∃ n > N, c k * c n < 0 := by
  let S := (range (N+1)).erase k
  let Q : ℝ[X] := ∏ j ∈ S, (X - C (j : ℝ))
  have value (n : ℕ) : Q.eval (n : ℝ) = ∏ j ∈ S, ((n : ℝ) - j) := by
    simp [Q, eval_prod]
  have nz : Q.eval (k : ℝ) ≠ 0 := by
    rw [value, prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hj).1.symm)
  have zero : HasSum (fun n : ℕ => Q.eval (n : ℝ) ^ 2 * (c k * c n)) 0 := by
    apply (h (Q^2 * C (c k))).congr_fun
    intro n
    rw [eval_mul, eval_pow, eval_C, mul_assoc]
  by_contra! no
  have nonneg (n : ℕ) (ne : n ≠ k) : 0 ≤ Q.eval (n : ℝ) ^ 2 * (c k * c n) := by
    rcases le_or_gt n N with le | gt
    · have mem : n ∈ S := mem_erase.mpr ⟨ne, mem_range.mpr (Nat.lt_succ_of_le le)⟩
      rw [value, prod_eq_zero mem (sub_self (n : ℝ)), zero_pow (by decide), zero_mul]
    · exact mul_nonneg (sq_nonneg _) (no n gt)
  have pos := mul_pos (sq_pos_of_ne_zero nz) (mul_self_pos.mpr hk)
  exact pos.not_ge ((zero.summable.le_tsum k nonneg).trans_eq zero.tsum_eq)

/-- Both signs occur beyond every cutoff, even if many intermediate
rates vanish. -/
theorem Vanishes.both_above (h : Vanishes c) (hk : c k ≠ 0) (N : ℕ) :
    (∃ n > N, 0 < c n) ∧ ∃ n > N, c n < 0 := by
  obtain ⟨n, hn, neg⟩ := h.opposite hk N
  obtain ⟨m, hm, next⟩ := h.opposite (right_ne_zero_of_mul neg.ne) n
  rcases mul_neg_iff.mp next with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨⟨n,hn,a⟩, ⟨m,hn.trans hm,b⟩⟩
  · exact ⟨⟨m,hn.trans hm,b⟩, ⟨n,hn,a⟩⟩

end APulso.SignMoments
