import Water
import Mathlib.Algebra.Polynomial.Roots

/-! Two surface samples with a common clock. The probe reads an
interpolated component and discards its sign. The hypotheses about
isolation and a common clock are checked separately in the pool. -/

namespace Water.Crossing
open APulso Real Polynomial
noncomputable section

def position (δ t : ℝ) := (1 - fast exp t / slow exp t) / δ

theorem increasing {δ : ℝ} (hd : 0 < δ) : StrictMono (position δ) := by
  intro t u h
  simp only [position,fast,slow,← exp_sub]
  apply div_lt_div_of_pos_right _ hd
  apply sub_lt_sub_left
  exact exp_lt_exp.mpr (by linarith)

theorem span {T : ℝ} (pos : 0 < T) :
    let δ := 1 - fast exp T / slow exp T
    0 < δ ∧ position δ T = 1 := by
  have h : 0 < 1 - fast exp T / slow exp T := by
    rw [fast,slow,sub_pos,div_lt_one (exp_pos _),exp_lt_exp]
    linarith
  exact ⟨h,div_self h.ne'⟩

/-- Choose the two amplitudes to give a line in the new coordinate
after removal of the common slow decay. -/
def top (δ a b t : ℝ) : ℝ :=
  let p := step t (Column.moments (a+b/δ) (-b/δ))
  surfaceVelocity π (√2) p.1 p.2

theorem top_eq {δ t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) (a b : ℝ) :
    top δ a b t = slow exp t * (a + b * position δ t) := by
  unfold top
  rw [(column _ _ t ht).2.2]
  dsimp only
  rw [surface_eq,Column.read_profile]
  simp [Toromi.TorusSeries.angle,Fin.sum_univ_three,position,slow,fast]
  field_simp
  ring

def sample (δ a b c d t r : ℝ) :=
  (1 - r/(1+r)) * top δ a b t + r/(1+r) * top δ c d t

def cubic (a b c d : ℝ) : ℝ[X] :=
  monomial 0 a + monomial 1 b + monomial 2 c + monomial 3 d

theorem degree (a b c d : ℝ) : (cubic a b c d).natDegree ≤ 3 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp [cubic,coeff_monomial,coeff_C,show n ≠ 0 by omega,show 1 ≠ n by omega,
    show 2 ≠ n by omega,show 3 ≠ n by omega]

theorem probe {δ t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) (a b c d : ℝ) :
    sample δ a b c d t (position δ t ^ 2) =
      slow exp t / (1 + position δ t ^ 2) * (cubic a b c d).eval (position δ t) := by
  rw [sample,top_eq hd ht,top_eq hd ht]
  simp [cubic,eval_monomial]
  have pos : 0 < 1 + position δ t ^ 2 := by positivity
  field_simp
  ring

/-- Seven unsigned samples determine a cubic up to common reversal. -/
theorem seven {p q : ℝ[X]} (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3)
    {f : Fin 7 → ℝ} (distinct : Function.Injective f)
    (same : ∀ i, (p.eval (f i))^2 = (q.eval (f i))^2) : p = q ∨ p = -q := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ distinct (by simpa using same) ?_
  rw [natDegree_pow,natDegree_pow,Fintype.card_fin]
  omega

def product (a b c d : ℝ) := (a+b)*(c+d)

private theorem read (a b c d : ℝ) :
    let p := cubic a b c d
    (p.coeff 0 + p.coeff 1)*(p.coeff 2 + p.coeff 3) = product a b c d := by
  simp [product,cubic,coeff_monomial]

theorem predict {δ : ℝ} (hd : 0 < δ) {t : Fin 7 → ℝ} (ht : ∀ i, 0 ≤ t i)
    (distinct : Function.Injective t)
    {a b c d u v w x : ℝ}
    (same : ∀ i, |sample δ a b c d (t i) (position δ (t i) ^ 2)| =
                  |sample δ u v w x (t i) (position δ (t i) ^ 2)|) :
    product a b c d = product u v w x := by
  have e := seven (degree a b c d) (degree u v w x)
    ((increasing hd).injective.comp distinct) (by
    intro i
    have h := same i
    rw [probe hd (ht i),probe hd (ht i),abs_mul,abs_mul] at h
    have pos : 0 < |slow exp (t i) / (1 + position δ (t i)^2)| := by
      unfold slow
      positivity
    exact sq_eq_sq_iff_eq_or_eq_neg.mpr (abs_eq_abs.mp (mul_left_cancel₀ pos.ne' h)))
  rw [← read,← read u v w x]
  rcases e with e|e
  · rw [e]
  rw [e]
  simp only [coeff_neg]
  ring

theorem finish {δ t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) (endpt : position δ t = 1)
    (a b c d : ℝ) :
    top δ a b t * top δ c d t = slow exp t ^ 2 * product a b c d := by
  rw [top_eq hd ht,top_eq hd ht,endpt,product]
  ring

/-- With odds z instead of z² even the signed trace loses a direction. -/
theorem control {δ t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) (a b c d s : ℝ) :
    sample δ a (b+s) (c-s) d t (position δ t) = sample δ a b c d t (position δ t) := by
  simp only [sample,top_eq hd ht,div_eq_mul_inv]
  have pos : 0 ≤ position δ t := by
    unfold position fast slow
    apply div_nonneg _ hd.le
    rw [sub_nonneg,div_le_one (exp_pos _),exp_le_exp]
    linarith
  have unit := mul_inv_cancel₀ (show 1 + position δ t ≠ 0 by positivity)
  linear_combination -s * slow exp t * position δ t * unit

theorem changed :
    product 0.06 (-0.24) 0.12 0.08 < 0 ∧
    0 < product 0.06 (-0.24+0.19) (0.12-0.19) 0.08 := by norm_num [product]

end
end Water.Crossing
