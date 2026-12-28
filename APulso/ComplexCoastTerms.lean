import APulso.Slice
import Mathlib.Analysis.Complex.HasPrimitives

/-! One entire term for each number of interactions with the cosine shear.
The bound is independent of the row. Along a ray in the closed right
half-plane the undifferentiated heat multipliers have norm at most one. -/

namespace APulso.Interference.Cosine.ComplexCoast
open Complex Set Metric
noncomputable section

def rate (j : ℤ) : ℂ := ((1+(j:ℝ)^2:ℝ):ℂ)

def gust (s : ℂ) : ℂ := -I * exp (-s)

def source (j : ℤ) (f : ℤ → ℂ → ℂ) (s : ℂ) :=
  exp (rate j * s) * (gust s * (f (j-1) s + f (j+1) s))

def term (c : ℤ → ℂ) : ℕ → ℤ → ℂ → ℂ
  | 0, j, s => exp (-rate j * s) * c j
  | n+1, j, s => exp (-rate j * s) * wedgeIntegral 0 s (source j (term c n))

variable (c : ℤ → ℂ)

theorem term_start (n : ℕ) (j : ℤ) : term c (n+1) j 0 = 0 := by
  simp [term,wedgeIntegral]

theorem term_heat (j : ℤ) (s : ℂ) : HasDerivAt (term c 0 j) (-rate j * term c 0 j s) s := by
  simp only [term]
  apply ((((hasDerivAt_id' s).const_mul (-rate j)).cexp).mul_const (c j)).congr_deriv
  ring

private theorem step {n : ℕ} (d : ∀ i, Differentiable ℂ (term c n i)) (j : ℤ) (s : ℂ) :
    HasDerivAt (term c (n+1) j)
      (-rate j * term c (n+1) j s +
        gust s * (term c n (j-1) s + term c n (j+1) s)) s := by
  have ds : DifferentiableOn ℂ (source j (term c n)) (ball 0 (‖s‖+1)) := by
    unfold source gust
    exact (Differentiable.mul (by fun_prop)
      (Differentiable.mul (by fun_prop) ((d _).add (d _)))).differentiableOn
  have p := ds.isConservativeOn.hasDerivAt_wedgeIntegral ds.continuousOn
    (show s ∈ ball 0 (‖s‖+1) by simp)
  simp only [term]
  apply ((((hasDerivAt_id' s).const_mul (-rate j)).cexp).mul p).congr_deriv
  dsimp only [source]
  rw [← mul_assoc (exp _) (exp _),← exp_add,show -rate j * s + rate j * s = 0 by ring,
    exp_zero]
  ring

theorem entire (n : ℕ) (j : ℤ) : Differentiable ℂ (term c n j) := by
  induction n generalizing j with
  | zero => exact fun s => (term_heat c j s).differentiableAt
  | succ n ih => exact fun s => (step c ih j s).differentiableAt

theorem term_rate (n : ℕ) (j : ℤ) (s : ℂ) : HasDerivAt (term c (n+1) j)
    (-rate j * term c (n+1) j s +
      gust s * (term c n (j-1) s + term c n (j+1) s)) s :=
  step c (entire c n) j s

private theorem heat_norm (j : ℤ) {s : ℂ} (hs : 0 ≤ s.re) : ‖exp (-rate j * s)‖ ≤ 1 := by
  rw [norm_exp,Real.exp_le_one_iff,neg_mul,neg_re,rate,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact neg_nonpos.mpr (mul_nonneg (by positivity) hs)

private theorem gust_norm {s : ℂ} (hs : 0 ≤ s.re) : ‖gust s‖ ≤ 1 := by
  simpa [gust,norm_mul,norm_exp] using hs

def major (M R : ℝ) (n : ℕ) := M * ((2*R)^n / n.factorial)

private theorem major_rate (M R : ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun v => major M (v * R) (n+1)) (2 * major M (u * R) n * R) u := by
  unfold major
  apply (((((hasDerivAt_id' u).mul_const R).const_mul 2).pow (n+1)).div_const
    ((n+1).factorial : ℝ) |>.const_mul M).congr_deriv
  simp only [Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

private theorem ray (n : ℕ) (j : ℤ) (s : ℂ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => exp (-rate j * (s-v*s)) * term c (n+1) j (v*s))
      (exp (-rate j * (s-u*s)) * (gust (u*s) *
        (term c n (j-1) (u*s) + term c n (j+1) (u*s))) * s) u := by
  have seg := (hasDerivAt_id' u).ofReal_comp.mul_const s
  apply ((((seg.const_sub s).const_mul (-rate j)).cexp).mul
    ((term_rate c n j (u*s)).comp u seg)).congr_deriv
  simp only [Function.comp_apply,ofReal_one]
  ring

/-- The term with n interactions is bounded by the corresponding
term of the exponential series, even at imaginary times. -/
theorem term_bound {M : ℝ} (cap : ∀ i, ‖c i‖ ≤ M) (n : ℕ) (j : ℤ) {s : ℂ}
    (hs : 0 ≤ s.re) : ‖term c n j s‖ ≤ major M ‖s‖ n := by
  induction n generalizing j s with
  | zero =>
    simp only [term,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (heat_norm j hs)).trans (by simpa [major] using cap j)
  | succ n ih =>
    let g := fun u : ℝ => exp (-rate j * (s-u*s)) * term c (n+1) j (u*s)
    have cont : Continuous g := continuous_iff_continuousAt.mpr fun u => (ray c n j s u).continuousAt
    have start : ‖g 0‖ ≤ major M (0 * ‖s‖) (n+1) := by simp [g,term_start,major]
    have e := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (cont.continuousOn (s := Icc 0 1)) (fun u _ => (ray c n j s u).hasDerivWithinAt)
      start (major_rate M ‖s‖ n) ?_ (right_mem_Icc.mpr zero_le_one)
    · simpa [g] using e
    intro u hu
    have front : 0 ≤ ((u:ℂ) * s).re := by rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]; exact mul_nonneg hu.1 hs
    have back : 0 ≤ (s - u*s).re := by
      rw [sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact sub_nonneg.mpr (mul_le_of_le_one_left hs hu.2.le)
    have two := (norm_add_le _ _).trans (add_le_add (ih (j-1) front) (ih (j+1) front))
    rw [norm_mul,norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (mul_le_of_le_one_left (by positivity) (heat_norm j back)).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (gust_norm front)).trans
    rwa [norm_mul,norm_real,Real.norm_of_nonneg hu.1,← two_mul] at two

end
end APulso.Interference.Cosine.ComplexCoast
