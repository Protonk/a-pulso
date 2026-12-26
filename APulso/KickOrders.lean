import APulso.ReturnSignal
import APulso.RowSilence

/-! Successive orders in the amplitude of a horizontal kick. Each real
coefficient is computed by a finite recursion on the full integer lattice.
The power of -i records the phase of the entire order. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set DrivenRows
noncomputable section

/-- One nearest-neighbor transfer, with the amplitude and phase removed. -/
def transfer (s : ℝ) (w : ℤ → ℝ → ℝ) (m : ℤ) (t : ℝ) : ℝ :=
  Real.exp (-(t-s)) * ((w (m-1) t + w (m+1) t) / 2)

/-- Coefficient of order n after dividing out the original kick.
A path starts at one of the two driven rows and makes n transfers. -/
def order (a : ℝ → ℝ) (s : ℝ) : ℕ → ℤ → ℝ → ℝ
  | 0, m, t => if m = 1 ∨ m = -1 then response (1+(m:ℝ)^2) s t (input a s) else 0
  | n+1, m, t => response (1+(m:ℝ)^2) s t (transfer s (order a s n) m)

variable {a : ℝ → ℝ} {s t H ε : ℝ}

theorem transfer_cont {w : ℤ → ℝ → ℝ} (cw : ∀ m, Continuous (w m)) (m : ℤ) :
    Continuous (transfer s w m) := by
  unfold transfer
  fun_prop

theorem order_cont (ca : Continuous a) (s : ℝ) (n : ℕ) (m : ℤ) :
    Continuous (order a s n m) := by
  induction n generalizing m with
  | zero =>
    by_cases h : m = 1 ∨ m = -1
    · simp only [show order a s 0 m = fun t => response (1+(m:ℝ)^2) s t (input a s)
        by funext; rw [order, if_pos h]]
      exact response_continuous _ _ (by unfold input; fun_prop)
    · rw [show order a s 0 m = fun _ => 0 by funext; rw [order, if_neg h]]
      exact continuous_const
  | succ n ih => exact response_continuous _ _ (transfer_cont ih _)

theorem order_init (a : ℝ → ℝ) (s : ℝ) (n : ℕ) (m : ℤ) : order a s n m s = 0 := by
  cases n <;> simp [order, response]

theorem order_parity (a : ℝ → ℝ) (s : ℝ) (n : ℕ) (m : ℤ) (h : (m+n)%2 = 0) (t : ℝ) :
    order a s n m t = 0 := by
  induction n generalizing m t with
  | zero => rw [order, if_neg (by omega)]
  | succ n ih =>
    have zero : transfer s (order a s n) m = fun _ => 0 := by
      funext x
      simp [transfer, ih (m-1) (by omega) x, ih (m+1) (by omega) x]
    simp [order, zero, response]

/-- One complex term of the normalized change. -/
def term (a : ℝ → ℝ) (ε s : ℝ) (n : ℕ) (m : ℤ) (t : ℝ) : ℂ :=
  order a s n m t • ((-Complex.I)^(n+1) * (ε:ℂ)^n)

def seriesPart (a : ℝ → ℝ) (ε s : ℝ) (n : ℕ) (m : ℤ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, term a ε s k m t

theorem seriesPart_succ (a : ℝ → ℝ) (ε s : ℝ) (n : ℕ) (m : ℤ) (t : ℝ) :
    seriesPart a ε s (n+1) m t = seriesPart a ε s n m t + term a ε s n m t :=
  Finset.sum_range_succ _ _

private theorem len (m : ℤ) : length (key m)^2 = 1+(m:ℝ)^2 := by
  simp [key,length,vector,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]

private theorem term_zero (a : ℝ → ℝ) (ε s : ℝ) (m : ℤ) :
    term a ε s 0 m = fun t => response (length (key m)^2) s t (input a s) • direction m := by
  funext t
  simp only [term, order, len, direction]
  split <;> simp

private theorem term_step (ca : Continuous a) (ε s : ℝ) (n : ℕ) (m : ℤ) (t : ℝ) :
    HasDerivAt (term a ε s (n+1) m)
      ((-(length (key m))^2) • term a ε s (n+1) m t + feed (term a ε s n) ε s m t) t := by
  have d := response_deriv (1+(m:ℝ)^2) s
    (transfer_cont (s := s) (order_cont ca s n) m) t
  apply (d.smul_const ((-Complex.I)^(n+1+1) * (ε:ℂ)^(n+1))).congr_deriv
  rw [len]
  simp only [term, order, transfer, feed, speed, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, pow_succ]
  ring

private theorem series_deriv (ca : Continuous a) (ε s : ℝ) (n : ℕ) (m : ℤ) (t : ℝ) :
    HasDerivAt (seriesPart a ε s (n+1) m)
      ((-(length (key m))^2) • seriesPart a ε s (n+1) m t +
        input a s t • direction m + feed (seriesPart a ε s n) ε s m t) t := by
  induction n with
  | zero =>
    have eq : seriesPart a ε s 1 m = term a ε s 0 m := by funext; simp [seriesPart]
    rw [eq, term_zero]
    have d := response_deriv (length (key m)^2) s
      (show Continuous (input a s) by unfold input; fun_prop) t
    apply (d.smul_const (direction m)).congr_deriv
    simp [add_smul, mul_smul, feed, seriesPart]
  | succ n ih =>
    have eq : seriesPart a ε s (n+1+1) m =
        fun x => seriesPart a ε s (n+1) m x + term a ε s (n+1) m x :=
      funext (seriesPart_succ _ _ _ _ _)
    rw [eq]
    apply (ih.add (term_step ca ε s n m t)).congr_deriv
    simp only [feed, seriesPart_succ, smul_add, mul_add]
    abel

private theorem series_cont (ca : Continuous a) (ε s : ℝ) (n : ℕ) (m : ℤ) :
    Continuous (seriesPart a ε s n m) := by
  cases n with
  | zero =>
    rw [show seriesPart a ε s 0 m = fun _ => 0 by funext; simp [seriesPart]]
    exact continuous_const
  | succ n => exact continuous_iff_continuousAt.mpr fun t =>
      (series_deriv ca ε s n m t).continuousAt

variable {z : ℤ → ℝ → ℂ}

/-- The next unaccounted transport is bounded using all rows, at all
earlier times. No remainder from a spatial truncation enters the bound. -/
theorem RowSystem.order_error (hz : RowSystem z a ε s H) (ca : Continuous a)
    (small : |ε| * (H-s) < 1) (n : ℕ) (m : ℤ) (t : ℝ) (ht : t ∈ Icc s H) :
    ‖z m t - seriesPart a ε s (n+1) m t‖ ≤
      (|ε| * (H-s))^n * feedbackCost a ε s H := by
  induction n generalizing m t with
  | zero =>
    have h := hz.restrict ht.2
    have ht' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht.2 s) (abs_nonneg ε)) small
    have size (i : ℤ) : ‖direction i‖ ≤ 1 := by unfold direction; split <;> simp
    have err := feedback_error (rate := fun i => length (key i)^2) ht.1
      (abs_nonneg ε) ht' (show ContinuousOn (input a s) (Icc s t) by unfold input; fun_prop)
      (fun _ => sq_nonneg _) size h.cont h.feed_cont h.bounded h.init
      h.law (feed_bound (ε := ε)) m
    simp only [pow_zero, one_mul, seriesPart, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, term_zero]
    exact err.trans (feedbackCost_mono ca small ht)
  | succ n ih =>
    let diff (k : ℕ) (i : ℤ) (x : ℝ) := z i x - seriesPart a ε s (k+1) i x
    have cd (k i) : ContinuousOn (diff k i) (Icc s t) :=
      ((hz.cont i).sub (series_cont ca ε s _ i).continuousOn).mono (Icc_subset_Icc_right ht.2)
    let M := (|ε| * (H-s))^n * feedbackCost a ε s H
    have hM : 0 ≤ M := (norm_nonneg _).trans (ih m t ht)
    have cf : ContinuousOn (feed (diff n) ε s m) (Icc s t) :=
      ContinuousOn.mul (by unfold speed; fun_prop) ((cd _ _).add (cd _ _))
    have init : diff (n+1) m s = 0 := by simp [diff, seriesPart, term, order_init, hz.init]
    have law (x : ℝ) (hx : x ∈ Ico s t) : HasDerivWithinAt (diff (n+1) m)
        ((-(length (key m))^2) • diff (n+1) m x + (0:ℝ) • (0:ℂ) +
          feed (diff n) ε s m x) (Ici x) x := by
      apply ((hz.law m x ⟨hx.1,hx.2.trans_le ht.2⟩).sub
        (series_deriv ca ε s (n+1) m x).hasDerivWithinAt).congr_deriv
      simp only [diff, feed, smul_sub, zero_smul, mul_add, mul_sub]
      abel
    have h := row_error (b := fun _ => 0) ht.1 (sq_nonneg _) (cd (n+1) m)
      continuousOn_const cf init law (fun x hx =>
        feed_bound (z := diff n) (ε := ε) M ih m x ⟨hx.1,hx.2.trans ht.2⟩)
    rw [smul_zero, sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s)
      (mul_nonneg (abs_nonneg ε) hM)).trans_eq (by unfold M; ring))

end
end APulso.Nine
