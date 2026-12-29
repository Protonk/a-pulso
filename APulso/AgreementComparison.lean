import APulso.AgreementJet
import APulso.AgreementPrice

/-! Compare the common rows through actual derivatives of the odd
rows. Two histories with the same vertical input give a homogeneous
equation by subtraction, even for an input without derivatives. -/

namespace APulso.Agreement
open OddPair Set Filter
open scoped Topology
noncomputable section

/-- Rotated vertical rows with reflection at zero. The horizontal
coefficient is d and the prescribed vertical coefficients are b. -/
structure Rows (a : ℕ → ℝ → ℝ) (d : ℝ → ℝ) (b : ℕ → ℝ → ℝ) (s H : ℝ) : Prop where
  head : ∀ t ∈ Ico s H, HasDerivWithinAt (a 0)
    (-a 0 t - 2*d t*a 1 t + b 0 t) (Ici t) t
  tail : ∀ j, ∀ t ∈ Ico s H, HasDerivWithinAt (a (j+1))
    (-rate (j+1)*a (j+1) t + d t*(a j t - a (j+2) t) + b (j+1) t) (Ici t) t

variable {a b c : ℕ → ℝ → ℝ} {d : ℝ → ℝ} {s H t : ℝ}

theorem Rows.sub_inputs {f : ℕ → ℝ → ℝ} (h : Rows a d b s H) (g : Rows c d f s H) :
    Rows (a-c) d (b-f) s H := by
  constructor
  · intro x hx
    apply ((h.head x hx).sub (g.head x hx)).congr_deriv
    simp only [Pi.sub_apply]
    ring
  · intro j x hx
    apply ((h.tail j x hx).sub (g.tail j x hx)).congr_deriv
    simp only [Pi.sub_apply]
    ring

theorem Rows.sub (h : Rows a d b s H) (g : Rows c d b s H) :
    Rows (a-c) d 0 s H := by
  simpa only [sub_self] using h.sub_inputs g

/-- Reflection gives the outside value at the first odd level. -/
def priorOdd (a : ℕ → ℝ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => -a 1 t
  | k+1 => a (2*k+1) t

theorem Rows.window (h : Rows a d b s H) (ht : t ∈ Ico s H)
    (shear : HasDerivWithinAt d (-d t) (Ici t) t) (k : ℕ) :
    Window k t d (a (2*k)) (a (2*k+1)) (a (2*k+2))
      (priorOdd a t k) (a (2*k+3) t) (b (2*k) t) (b (2*k+2) t) := by
  refine ⟨shear, ?_, h.tail (2*k+1) t ht⟩
  cases k with
  | zero =>
    apply (h.head t ht).congr_deriv
    norm_num [priorOdd, rate]
    ring
  | succ k => exact h.tail (2*k+1) t ht

theorem Rows.middle (h : Rows a d 0 s H) (ht : t ∈ Ico s H) (k : ℕ) :
    MiddleLaw k t d (a (2*k)) (a (2*k+1)) (a (2*k+2)) := by
  filter_upwards [Ico_mem_nhdsGE ht.2] with x hx
  simpa only [Pi.zero_apply, add_zero, inflow] using
    h.tail (2*k) x ⟨ht.1.trans hx.1,hx.2⟩

def evenValue (a : ℕ → ℝ → ℝ) (t : ℝ) (k : ℕ) := a (2*k) t
def oddRate (a : ℕ → ℝ → ℝ) (t : ℝ) (k : ℕ) := rightRate (a (2*k+1)) t
def oddSecond (a : ℕ → ℝ → ℝ) (t : ℝ) (k : ℕ) := rightRate (rightRate (a (2*k+1))) t

theorem Rows.rate_formula (h : Rows a d b s H) (ht : t ∈ Ico s H) (k : ℕ) :
    oddRate a t k = -rate (2*k+1)*a (2*k+1) t +
      transfer (d t) (evenValue a t) k + b (2*k+1) t :=
  (h.tail (2*k) t ht).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Fix the odd values and the input. With decay, the first rates
coincide exactly when every common value agrees or the shear vanishes. -/
theorem Rows.compare (h : Rows a d b s H) (g : Rows c d b s H) (ht : t ∈ Ico s H)
    (same : ∀ k, a (2*k+1) t = c (2*k+1) t)
    (ha : Tendsto (evenValue a t) atTop (𝓝 0))
    (hc : Tendsto (evenValue c t) atTop (𝓝 0)) :
    oddRate a t = oddRate c t ↔ d t = 0 ∨ evenValue a t = evenValue c t := by
  rw [← transfer_eq_iff (d t) ha hc]
  simp only [funext_iff, h.rate_formula ht, g.rate_formula ht, same, add_left_inj, add_right_inj]

theorem Rows.first (h : Rows a d 0 s H) (ht : t ∈ Ico s H)
    (zero : ∀ k, a (2*k+1) t = 0) :
    oddRate a t = transfer (d t) (evenValue a t) := by
  funext k
  simp [h.rate_formula ht, zero]

theorem Rows.second (h : Rows a d 0 s H) (ht : t ∈ Ico s H)
    (shear : HasDerivWithinAt d (-d t) (Ici t) t) (k : ℕ)
    (zero : ∀ i ≤ k+1, a (2*i+1) t = 0) :
    oddSecond a t k + (1 + rate (2*k+1) + rate (2*k+2)) * oddRate a t k =
      4 * ↑(2*k+1 : ℕ) * d t * evenValue a t k := by
  have before : priorOdd a t k = 0 := by
    cases k with
    | zero => exact neg_eq_zero.mpr (zero 0 (by decide))
    | succ j => exact zero j (by omega)
  have win := h.window ht shear k
  rw [before, show a (2*k+3) t = 0 from zero (k+1) le_rfl] at win
  exact win.two_rates (h.middle ht k) (zero k (by omega))

/-- Apply to one motion with no vertical input or to h.sub g for
two motions under a shared input. At one rate the boundary matters.
At two rates no common row past 2N needs prescribing. -/
theorem Rows.prices (h : Rows a d 0 s H) (ht : t ∈ Ico s H)
    (shear : HasDerivWithinAt d (-d t) (Ici t) t) (hd : 0 ≤ d t)
    (zero : ∀ k, a (2*k+1) t = 0) (N : ℕ) :
    (evenValue a t (N+1) = 0 →
      d t * commonSize (evenValue a t) N ≤ price N * firstSize (oddRate a t) N) ∧
    d t * commonSize (evenValue a t) N ≤
      5/4 * firstSize (oddRate a t) N + 1/2 * secondSize (oddSecond a t) N := by
  refine ⟨fun last => ?_, two_rates hd fun k _ => h.second ht shear k fun i _ => zero i⟩
  rw [h.first ht zero]
  exact one_rate hd last

/-- A finite run of equal common entries attains the one-rate price.
The inner first rates vanish while the second rates recover the entry.
Only values through row 2N+2 enter these conclusions. -/
theorem Rows.plateau_rates (h : Rows a d 0 s H) (ht : t ∈ Ico s H)
    (shear : HasDerivWithinAt d (-d t) (Ici t) t) (hd : 0 ≤ d t) {N : ℕ} {A : ℝ}
    (zero : ∀ k ≤ N, a (2*k+1) t = 0)
    (tie : ∀ k ≤ N+1, evenValue a t k = plateau N A k) :
    (∀ k < N, oddRate a t k = 0 ∧ oddSecond a t k = 4 * ↑(2*k+1 : ℕ) * d t * A) ∧
    oddRate a t N = d t * A ∧
    d t * commonSize (evenValue a t) N = price N * firstSize (oddRate a t) N := by
  have rates (k : ℕ) (hk : k ≤ N) : oddRate a t k = transfer (d t) (plateau N A) k := by
    simp [h.rate_formula ht, zero k hk, transfer, tie k (by omega), tie (k+1) (by omega)]
  refine ⟨?_, by rw [rates N le_rfl, plateau_transfer, if_pos rfl], ?_⟩
  · intro k hk
    have first : oddRate a t k = 0 := by
      rw [rates k hk.le, plateau_transfer, if_neg hk.ne]
    have second := h.second ht shear k fun i hi => zero i (hi.trans hk)
    rw [first, mul_zero, add_zero, tie k (by omega), plateau, if_pos hk.le] at second
    exact ⟨first, second⟩
  · have es : commonSize (evenValue a t) N = commonSize (plateau N A) N := by
      unfold commonSize
      congr 1
      exact Finset.sum_congr rfl fun k hk => by rw [tie k (Finset.mem_range.mp hk).le]
    have vs : firstSize (oddRate a t) N = firstSize (transfer (d t) (plateau N A)) N := by
      unfold firstSize
      congr 1
      exact Finset.sum_congr rfl fun k hk => by
        rw [rates k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    obtain ⟨l,r⟩ := plateau_sizes N A (d t)
    rw [es, vs, l, r, abs_mul, abs_of_nonneg hd]
    ring

end
end APulso.Agreement
