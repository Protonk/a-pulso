import Water.Surface

/-! Average a depth mode on the interval from the free surface to a
given fraction of the resting depth. The bed has coordinate one. -/

namespace Water.StripDepth

def weight {R : Type} [Mul R] [Div R] (sine : R → R) (angle fraction : R) :=
  sine (angle * fraction) / (angle * fraction)

def coupling {R : Type} [Mul R] [OfNat R 2] (root : R → R) (g H k b : R) :=
  root (2*g*H) * k * b

def resistance {R : Type} [Mul R] (r j : R) := r * j * j

open Real
noncomputable section

theorem average {a f : ℝ} (ha : 0 < a) :
    (∫ z in (0:ℝ)..f, cos (a*z)) / f = weight sin a f := by
  have diff (z : ℝ) :
      HasDerivAt (fun x : ℝ => sin (a*x)/a) (cos (a*z)) z := by
    convert (((hasDerivAt_id' z).const_mul a).sin.div_const a) using 1
    all_goals first | rfl | field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => diff z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [weight, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- No odd mode is orthogonal to a depth-independent pressure acceleration. -/
theorem odd_weight (n : ℕ) :
    weight sin ((2*n+1)*π/2) 1 = (-1:ℝ)^n / ((2*n+1)*π/2) := by
  rw [weight, mul_one, show (2*(n:ℝ)+1)*π/2 = π/2 + n*π by ring,
      sin_add_nat_mul_pi, sin_pi_div_two, mul_one]

theorem odd_nonzero (n : ℕ) : weight sin ((2*n+1)*π/2) 1 ≠ 0 := by
  rw [odd_weight]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

theorem fourth_step {x : ℝ} (hx : 1 < x) :
    1/x^4 ≤ 1/(6*(x-1)^3) - 1/(6*(x+1)^3) := by
  have hp : 0 < x-1 := by linarith
  have he : 0 < x := by linarith
  field_simp
  nlinarith [show 1 ≤ x^2 by nlinarith, sq_nonneg (x^2-1)]

theorem third_step {x : ℝ} (hx : 1 < x) :
    1/x^3 ≤ 1/(4*(x-1)^2) - 1/(4*(x+1)^2) := by
  have hp : 0 < x-1 := by linarith
  have he : 0 < x := by linarith
  field_simp
  nlinarith

/-- Bound any finite extension of n odd modes, starting with 1. -/
theorem tail (n m p : ℕ) (hn : 0 < n) (f : ℝ → ℝ)
    (step : ∀ x : ℝ, 1 < x → 1/x^p ≤ f (x-1) - f (x+1)) :
    ∑ i ∈ Finset.range m, 1 / (2*((n:ℝ)+i)+1)^p ≤ f (2*n) - f (2*((n:ℝ)+m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hi := step (2*((n:ℝ)+m)+1) (by
      have h : 0 < (n:ℝ) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [show 2*((n:ℝ)+m)+1-1 = 2*((n:ℝ)+m) by ring,
        show 2*((n:ℝ)+m)+1+1 = 2*((n:ℝ)+(m+1)) by ring] at hi
    linarith

theorem fourth_tail (n m : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range m, 1 / (2*((n:ℝ)+i)+1)^4 ≤ 1 / (6*(2*(n:ℝ))^3) :=
  (tail n m 4 hn (fun y => 1/(6*y^3)) (fun _ h => fourth_step h)).trans
    (sub_le_self _ (by positivity))

theorem third_tail (n m : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range m, 1 / (2*((n:ℝ)+i)+1)^3 ≤ 1 / (4*(2*(n:ℝ))^2) :=
  (tail n m 3 hn (fun y => 1/(4*y^2)) (fun _ h => third_step h)).trans
    (sub_le_self _ (by positivity))

end
end Water.StripDepth
