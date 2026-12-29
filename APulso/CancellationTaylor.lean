import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform bound on coefficients at one radius gives a finite
Taylor test at a smaller radius, independent of the degree. -/

namespace APulso.Agreement
open Polynomial Finset
noncomputable section

/-- Sum the absolute values of the monomials at radius R. -/
def coefficientMass (R : ℝ) (p : ℝ[X]) : ℝ :=
  p.sum fun k a => |a| * R ^ k

variable {R S : ℝ}

private theorem mass_on {p : ℝ[X]} {s : Finset ℕ} (hs : p.support ⊆ s) (R : ℝ) :
    coefficientMass R p = ∑ i ∈ s, |p.coeff i| * R ^ i :=
  Polynomial.sum_eq_of_subset _ (by simp) hs

theorem coefficientMass_nonneg (hR : 0 ≤ R) (p : ℝ[X]) : 0 ≤ coefficientMass R p :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem coefficientMass_mono (hR : 0 ≤ R) (h : R ≤ S) (p : ℝ[X]) :
    coefficientMass R p ≤ coefficientMass S p :=
  Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR h i) (abs_nonneg _)

@[simp] theorem coefficientMass_zero (R : ℝ) : coefficientMass R 0 = 0 := by
  simp [coefficientMass]

@[simp] theorem coefficientMass_C (R a : ℝ) : coefficientMass R (C a) = |a| := by
  simp [coefficientMass]

@[simp] theorem coefficientMass_one (R : ℝ) : coefficientMass R 1 = 1 := by
  simpa using coefficientMass_C R 1

@[simp] theorem coefficientMass_X (R : ℝ) : coefficientMass R X = R := by
  simp [coefficientMass]

@[simp] theorem coefficientMass_monomial (R : ℝ) (i : ℕ) (a : ℝ) :
    coefficientMass R (monomial i a) = |a| * R ^ i :=
  Polynomial.sum_monomial_index a _ (by simp)

@[simp] theorem coefficientMass_neg (R : ℝ) (p : ℝ[X]) :
    coefficientMass R (-p) = coefficientMass R p := by
  simp [coefficientMass, Polynomial.sum_def]

@[simp] theorem coefficientMass_smul (R a : ℝ) (p : ℝ[X]) :
    coefficientMass R (a • p) = |a| * coefficientMass R p := by
  unfold coefficientMass
  rw [Polynomial.sum_smul_index _ _ _ (by simp)]
  simp only [Polynomial.sum_def, Finset.mul_sum, abs_mul, mul_assoc]

theorem coefficientMass_add (hR : 0 ≤ R) (p q : ℝ[X]) :
    coefficientMass R (p + q) ≤ coefficientMass R p + coefficientMass R q := by
  rw [mass_on support_add, mass_on (subset_union_left (s₂ := q.support)),
    mass_on (subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le ..) (pow_nonneg hR _)

theorem coefficientMass_sum {ι : Type*} (hR : 0 ≤ R) (s : Finset ι) (f : ι → ℝ[X]) :
    coefficientMass R (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficientMass R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coefficientMass_add hR _ _).trans (add_le_add le_rfl ih)

theorem coefficientMass_mul (hR : 0 ≤ R) (p q : ℝ[X]) :
    coefficientMass R (p * q) ≤ coefficientMass R p * coefficientMass R q := by
  rw [Polynomial.mul_eq_sum_sum]
  simp only [Polynomial.sum_def]
  conv_rhs => unfold coefficientMass; rw [Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
  refine (coefficientMass_sum hR _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (coefficientMass_sum hR _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [coefficientMass_monomial, abs_mul, pow_add]
  exact le_of_eq (by ring)

theorem coefficientMass_prod {ι : Type*} (hR : 0 ≤ R) (s : Finset ι) (f : ι → ℝ[X]) :
    coefficientMass R (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coefficientMass R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coefficientMass_mul hR _ _).trans
      (mul_le_mul_of_nonneg_left ih (coefficientMass_nonneg hR _))

theorem coefficientMass_pow (hR : 0 ≤ R) (p : ℝ[X]) (n : ℕ) :
    coefficientMass R (p ^ n) ≤ coefficientMass R p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coefficientMass_mul hR _ _).trans
      (mul_le_mul_of_nonneg_right ih (coefficientMass_nonneg hR _))

theorem coefficientMass_taylor (hR : 0 ≤ R) (p : ℝ[X]) (h : ℝ) :
    coefficientMass R (taylor h p) ≤ coefficientMass (R + |h|) p := by
  conv_lhs => rw [p.as_sum_support, map_sum]
  refine (coefficientMass_sum hR _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [taylor_monomial]
  refine (coefficientMass_mul hR _ _).trans ?_
  rw [coefficientMass_C]
  refine mul_le_mul_of_nonneg_left ((coefficientMass_pow hR _ _).trans ?_) (abs_nonneg _)
  apply pow_le_pow_left₀ (coefficientMass_nonneg hR _)
  simpa only [coefficientMass_X, coefficientMass_C] using coefficientMass_add hR X (C h)

theorem abs_eval_le_coefficientMass (p : ℝ[X]) (x : ℝ) :
    |p.eval x| ≤ coefficientMass |x| p := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [coefficientMass, Polynomial.sum_def, abs_mul, abs_pow]

/-- Terms beyond order r lose at least a factor 2^(r+1) when the
radius is halved. -/
theorem coefficientMass_split (hR : 0 ≤ R) (p : ℝ[X]) (r : ℕ) :
    coefficientMass R p ≤ (∑ i ∈ range (r+1), |p.coeff i| * R^i) +
      coefficientMass (2*R) p / 2^(r+1) := by
  simp only [coefficientMass, Polynomial.sum_def]
  rw [← sum_filter_add_sum_filter_not p.support (fun i => i < r+1)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ => by positivity)) ?_
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun i => ¬i < r+1) p.support) (fun _ _ _ => by positivity))
  refine sum_le_sum fun i hi => ?_
  have hri : r+1 ≤ i := le_of_not_gt (mem_filter.mp hi).2
  calc
    _ ≤ |p.coeff i| * R^i * 2^i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hri) (by positivity)
    _ = |p.coeff i| * (2*R)^i := by rw [mul_pow]; ring

/-- If the value at zero has modulus at least one, the first r+1 terms
about h must account for at least half a unit when evaluated back at zero.
The cutoff depends on the coefficient bound, independently of the degree. -/
theorem taylor_floor_of_radius {p : ℝ[X]} {h M : ℝ} {r : ℕ} (hh : 0 < h) (hR : 3*h ≤ R)
    (unit : 1 ≤ |p.eval 0|) (cap : coefficientMass R p ≤ M) (cut : 2*M ≤ (2:ℝ)^(r+1)) :
    1/2 ≤ ∑ i ∈ range (r+1), |(taylor h p).coeff i| * h^i := by
  have base := abs_eval_le_coefficientMass (taylor h p) (-h)
  rw [taylor_eval, neg_add_cancel, abs_neg, abs_of_pos hh] at base
  have radius : 2*h + |h| ≤ R := by rw [abs_of_pos hh]; linarith
  have bound : coefficientMass (2*h) (taylor h p) ≤ M :=
    (coefficientMass_taylor (by positivity) p h).trans
      ((coefficientMass_mono (by positivity) radius p).trans cap)
  have rest : coefficientMass (2*h) (taylor h p) / 2^(r+1) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [bound, cut])
  linarith only [base, unit, rest, coefficientMass_split hh.le (taylor h p) r]

theorem taylor_floor {p : ℝ[X]} {h M : ℝ} {r : ℕ} (hh : 0 < h)
    (unit : 1 ≤ |p.eval 0|) (cap : coefficientMass (4*h) p ≤ M)
    (cut : 2*M ≤ (2:ℝ)^(r+1)) :
    1/2 ≤ ∑ i ∈ range (r+1), |(taylor h p).coeff i| * h^i :=
  taylor_floor_of_radius hh (by linarith) unit cap cut

end
end APulso.Agreement
