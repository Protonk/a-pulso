import APulso.EraseRows
import APulso.ThreadStrip
import APulso.ThreadTrace

/-! Real rows for a kick of four. Bounded solutions can be synthesized
linearly before identifying them with the actual fluid. -/

namespace APulso.Erase
open Set Real Nine Toromi.SuccessorProcedure
noncomputable section

abbrev Rows := ℕ → ℝ → ℝ

def side (F : Rows) (n : ℕ) (t : ℝ) := (-Complex.I)^n * (F n t:ℂ)
def both (F : Rows) (j : ℤ) := side F j.natAbs

@[simp] theorem side_norm (F : Rows) (n : ℕ) (t : ℝ) : ‖side F n t‖ = |F n t| := by
  simp [side,norm_pow]

structure System (a g : ℝ → ℝ) (F : Rows) : Prop where
  start : a 0 = 0
  profile : ∀ t, HasDerivAt a (g t - a t) t
  force : Continuous g
  init : ∀ n, F n 0 = 0
  central : ∀ t, HasDerivAt (F 0) (-F 0 t - 4 * p t * F 1 t + g t / 2) t
  next : ∀ t (m : ℕ), HasDerivAt (F (m+1))
    (-(1+(m+1:ℝ)^2)*F (m+1) t + 2*p t*(F m t - F (m+2) t)) t
  cap : ∃ b : ℕ → ℝ, Summable b ∧ ∀ m t, |F m t| ≤ b m

variable {d t : ℝ} {a g b f : ℝ → ℝ} {F G : Rows}

def centreBound := bound 1 + 2 * bound 0

theorem centre_pos : 0 < centreBound :=
  add_pos (bound_pos _) (mul_pos (by norm_num) (bound_pos _))

theorem tail_cap (hd : 0 ≤ d) (m : ℕ) (ht : 0 ≤ t) :
    |R d (m+1) t| ≤ (4 * (1/2)^m) * (p t ^ 2 * bound 0) := by
  have w : exp (-((m:ℝ)+2)*t) ≤ p t ^ 2 := by
    rw [← square,exp_le_exp]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ht]
  rw [R,abs_mul,abs_mul,abs_of_pos (coeff_pos _),abs_of_pos (exp_pos _),← mul_assoc]
  exact mul_le_mul (mul_le_mul (coeff_cap _) w (exp_pos _).le (by positivity))
    (uniform hd _ _ _) (abs_nonneg _) (by positivity)

theorem small (ht : 0 ≤ t) : p t ≤ 1 := exp_le_one_iff.mpr (by linarith)

theorem centre_cap (hd : 0 ≤ d) (ht : 0 ≤ t) :
    |R d 0 t| ≤ p t * centreBound := by
  rw [R,abs_mul,abs_of_pos (pp _)]
  apply mul_le_mul_of_nonneg_left _ (pp _).le
  unfold centreBound y
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine add_le_add (uniform hd _ _ _) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
    (by linarith))).trans (uniform hd _ _ _)

theorem system (hd : 0 ≤ d) : System (wave d) (drive d) (R d) := by
  refine ⟨wave_early hd le_rfl hd,wave_der hd,drive_cont hd,
    off hd (fun h => h.1.not_ge hd),zero_law hd,row_law hd,?_⟩
  let B := fun n : ℕ => (centreBound + 8 * bound 0) * (1/2)^n
  have cb := centre_pos
  have pb := bound_pos 0
  refine ⟨B,summable_geometric_two.mul_left _,fun m t => ?_⟩
  rcases le_or_gt 0 t with h|h
  · cases m with
    | zero =>
      apply (centre_cap hd h).trans
      simp only [B,pow_zero,mul_one]
      nlinarith [small h]
    | succ m =>
      apply (tail_cap hd m h).trans
      have l : p t ^ 2 ≤ 1 := by nlinarith [pp t,small h]
      simp only [B,pow_succ]
      nlinarith only [mul_nonneg (show 0 ≤ (1/2:ℝ)^m by positivity) cb.le,
        mul_nonneg (show 0 ≤ (1/2:ℝ)^m by positivity) (mul_nonneg (sub_nonneg.mpr l) pb.le)]
  rw [off hd (fun a => h.not_ge (hd.trans a.1.le)),abs_zero]
  unfold B
  positivity

def mix (c e : ℝ) (a b : ℝ → ℝ) (t : ℝ) := c*a t - e*b t
def combine (c e : ℝ) (F G : Rows) : Rows := fun n => mix c e (F n) (G n)

theorem System.combine (h : System a g F) (k : System b f G) (c e : ℝ) :
    System (mix c e a b) (mix c e g f) (Erase.combine c e F G) := by
  constructor
  · simp [mix,h.start,k.start]
  · intro t
    apply (((h.profile t).const_mul c).sub ((k.profile t).const_mul e)).congr_deriv
    unfold mix
    ring
  · exact (continuous_const.mul h.force).sub (continuous_const.mul k.force)
  · intro n
    simp [Erase.combine,mix,h.init,k.init]
  · intro t
    apply (((h.central t).const_mul c).sub ((k.central t).const_mul e)).congr_deriv
    unfold Erase.combine mix
    ring
  · intro t m
    apply (((h.next t m).const_mul c).sub ((k.next t m).const_mul e)).congr_deriv
    unfold Erase.combine mix
    ring
  obtain ⟨u,su,hu⟩ := h.cap
  obtain ⟨v,sv,hv⟩ := k.cap
  refine ⟨_,(su.mul_left |c|).add (sv.mul_left |e|),fun m t => ?_⟩
  apply (abs_sub _ _).trans
  simp only [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu m t) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hv m t) (abs_nonneg _))


private theorem System.side_law (h : System a g F) (m : ℕ) (t : ℝ) :
    HasDerivAt (side F (m+1))
      (-(1+((m:ℂ)+1)^2)*side F (m+1) t +
        (-Complex.I*2*(p t:ℂ)) * (side F m t + side F (m+2) t)) t := by
  apply ((h.next t m).ofReal_comp.const_mul _).congr_deriv
  unfold side
  push_cast
  rw [pow_add _ m 2,pow_succ,neg_sq,Complex.I_sq]
  ring

/-- Identification uses the same heat and transport coefficients as
the strong Fourier equation, including both neighbors at zero. -/
theorem System.rows (h : System a g F) {H : ℝ} {v : ℝ → State}
    (hv : Transverse a g 0 H 4 v) :
    ∀ j, ∀ t ∈ Icc 0 H, row (v t) j = both F j t := by
  apply Thread.rows_of_law hv h.start
  · obtain ⟨b,sb,cap⟩ := h.cap
    refine ⟨∑' i, b i,fun j t _ => ?_⟩
    rw [both,side_norm]
    exact (cap _ t).trans (sb.le_tsum _ (fun i _ => (abs_nonneg _).trans (cap i t)))
  · intro j
    simp [both,side,h.init]
  intro j t
  rcases lt_trichotomy j 0 with neg|rfl|pos
  · obtain ⟨m,hm⟩ : ∃ m : ℕ, j = -((m:ℤ)+1) := ⟨j.natAbs-1,by omega⟩
    simp only [both,if_neg neg.ne,add_zero,
      show (j-1).natAbs = m+2 by omega,show (j+1).natAbs = m by omega,
      show j.natAbs = m+1 by omega]
    apply (h.side_law m t).congr_deriv
    rw [hm,p]
    push_cast
    ring
  · apply ((h.central t).ofReal_comp.const_mul ((-Complex.I)^0)).congr_deriv
    norm_num [both,side,p]
    ring_nf
    simp [Complex.I_sq,sub_eq_add_neg]
  obtain ⟨m,hm⟩ : ∃ m : ℕ, j = (m:ℤ)+1 := ⟨j.natAbs-1,by omega⟩
  simp only [both,if_neg pos.ne',add_zero,
    show (j-1).natAbs = m by omega,show (j+1).natAbs = m+2 by omega,
    show j.natAbs = m+1 by omega]
  apply (h.side_law m t).congr_deriv
  rw [hm,p]
  push_cast
  ring

end
end APulso.Erase
