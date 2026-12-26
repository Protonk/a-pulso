import APulso.EraseWeight

/-! Scalar jets supported in a delayed interval. The exponential factor
in the second backward step must be differentiated along with the row. -/

namespace APulso.Erase
open Real Set Finset
noncomputable section

abbrev Jet := ℕ → ℝ → ℝ

structure Pulse (x : Jet) (s : ℝ) : Prop where
  der : ∀ n t, HasDerivAt (x n) (x (n+1) t) t
  off : ∀ n t, t ∉ Ioo s (s+1) → x n t = 0

variable {s B : ℝ} {x : Jet} {m : ℕ}

def damp : ℕ → Jet → ℕ → ℝ → ℝ
  | 0, f, j, t => exp (-2*t) * f j t
  | n+1, f, j, t => damp n f (j+1) t - 2 * damp n f j t

private theorem damp_off (h : Pulse x s) (n j : ℕ) (t : ℝ) (ht : t ∉ Ioo s (s+1)) :
    damp n x j t = 0 := by
  induction n generalizing j with
  | zero => simp [damp,h.off _ t ht]
  | succ n ih => simp [damp,ih]

private theorem damp_der (h : Pulse x s) (n j : ℕ) (t : ℝ) :
    HasDerivAt (damp n x j) (damp (n+1) x j t) t := by
  induction n generalizing j with
  | zero =>
    have de := (((hasDerivAt_id' t).const_mul (-2)).exp).mul (h.der j t)
    apply de.congr_deriv
    simp only [damp]
    ring
  | succ n ih => exact (ih (j+1)).sub ((ih j).const_mul 2)

private theorem damp_control (h : Pulse x s) (hs : 0 ≤ s) (pB : 0 ≤ B)
    (cap : ∀ n t, |x n t| ≤ B * W m n) (n j : ℕ) (t : ℝ) :
    |damp n x j t| ≤ (1 + (n:ℝ)/(j+n)) * (B * W m (j+n)) := by
  induction n generalizing j with
  | zero =>
    simp only [damp,Nat.cast_zero,zero_div,add_zero,one_mul,abs_mul,abs_of_pos (exp_pos _)]
    by_cases ht : t ∈ Ioo s (s+1)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
        (by linarith [ht.1]))).trans (cap _ _)
    rw [h.off _ _ ht,abs_zero,mul_zero]
    exact mul_nonneg pB (W_pos _ _).le
  | succ n ih =>
    rw [damp]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have cost : |damp n x j t| ≤ 2 * (B * W m (j+n)) := by
      apply (ih j).trans
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg pB (W_pos _ _).le)
      have : (n:ℝ)/(j+n) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
      linarith
    have gain := mul_le_mul_of_nonneg_left (W_next m (j+n)).1 pB
    have a := ih (j+1)
    rw [show j+1+n = j+n+1 by omega] at a
    push_cast at a gain ⊢
    rw [show (j:ℝ)+1+n = j+n+1 by ring] at a
    rw [show (j:ℝ)+(n+1) = j+n+1 by ring]
    have d : (0:ℝ) < j+n+1 := by positivity
    apply le_trans (add_le_add a (mul_le_mul_of_nonneg_left cost (by norm_num)))
    field_simp
    rw [← Nat.add_assoc]
    linarith only [gain]

/-- Multiplication by the decaying exponential costs a factor at most two,
uniformly in the derivative order. -/
theorem damp_bound (h : Pulse x s) (hs : 0 ≤ s) (pB : 0 ≤ B)
    (cap : ∀ n t, |x n t| ≤ B * W m n) (n : ℕ) (t : ℝ) :
    |damp n x 0 t| ≤ 2 * (B * W m n) := by
  have b := damp_control h hs pB cap n 0 t
  simp only [zero_add,Nat.cast_zero] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg pB (W_pos _ _).le)
  linarith [div_le_one_of_le₀ (le_refl (n:ℝ)) (by positivity)]

abbrev Stack := ℕ → Jet

def alpha (m : ℕ) : ℝ := 1 / ((m+2:ℝ)*(m+1))
def kappa (m : ℕ) : ℝ := 4 / ((m+2:ℝ)^2*(m+1)*(m+3))

def link (u : Stack) (m : ℕ) : Jet := fun j t =>
  alpha m * u (m+1) (j+1) t + kappa m * damp j (u (m+2)) 0 t

theorem link_pulse {u : Stack} (p : ∀ i, Pulse (u i) s) (m : ℕ) :
    Pulse (link u m) s := by
  constructor
  · intro n t
    exact (((p _).der (n+1) t).const_mul _).add ((damp_der (p _) n 0 t).const_mul _)
  · intro n t ht
    simp [link,(p _).off _ _ ht,damp_off (p _) _ _ t ht]

theorem link_bound {u : Stack} (p : ∀ i, Pulse (u i) s) (hs : 0 ≤ s) (pB : 0 ≤ B)
    (cap : ∀ m n t, |u m n t| ≤ B * W m n) (m n : ℕ) (t : ℝ) :
    |link u m n t| ≤ B/2 * (W m n - W (m+1) n) := by
  have ha : alpha m ≤ 1/(m+1:ℝ)^2 := by
    unfold alpha
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hk : kappa m ≤ 4/(m+1:ℝ)^2 := by
    unfold kappa
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) m,pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 4]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ alpha m by unfold alpha; positivity),
    abs_of_nonneg (show 0 ≤ kappa m by unfold kappa; positivity)]
  have d := damp_bound (p (m+2)) hs pB (cap (m+2)) n t
  have w := (cap (m+1) (n+1) t).trans (mul_le_mul_of_nonneg_left (W_next (m+1) n).2 pB)
  have d' := d.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (W_mono (m+1) n) pB) (by norm_num))
  refine (add_le_add (mul_le_mul ha w (abs_nonneg _) (by positivity))
    (mul_le_mul hk d' (abs_nonneg _) (by positivity))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (W_drop m n) (by positivity : 0 ≤ B/2))
  have w := W_pos (m+1) n
  have q : ((n:ℝ)+512)^2/16 + 8 ≤ (n+512:ℝ)^2/8 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  convert! mul_le_mul_of_nonneg_right q
    (show 0 ≤ B * W (m+1) n / (m+1:ℝ)^2 by positivity) using 1 <;> field_simp <;> ring

end
end APulso.Erase
