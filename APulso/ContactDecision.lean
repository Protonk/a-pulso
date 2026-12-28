import APulso.ContactSeries
import APulso.StockCompact

/-! A finite test for departure of direct help from zero.
All unobserved rows share a single allowance. -/

namespace APulso.Interference.Cosine
open Set
open Complex (I)
noncomputable section

theorem reading_alternative (M : ℝ) {C : Set (ℤ → ℂ)} (closed : IsClosed C) :
    (∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ c, Stock c M → c ∈ C →
      ∃ n ≤ N, ε ≤ |Contact.reading n c|) ∨
    ∃ c, Stock c M ∧ c ∈ C ∧ ∀ n, Contact.reading n c = 0 :=
  stock_alternative M closed _ fun n => (Contact.continuous_reading n).continuousOn

namespace Contact

variable {c : ℤ → ℂ}

/-- The centre value and the first two reflected sums. -/
structure Centre (c : ℤ → ℂ) : Prop where
  start : c 0 = 1
  one : c (-1) + c 1 = -4 + I
  two : c (-2) + c 2 = -6*I

theorem Centre.budget (h : Centre c) (cap : Stock c (20 * weight 2)) :
    2 * |(c (-2)).re| + 5 * ‖c (-3)‖ ≤ 20 := by
  have high : 5 * weight 2 ≤ weight (-3) := by
    have nn := weight_pos (-3)
    nlinarith [show (5 * weight 2)^2 ≤ weight (-3)^2 by
      rw [mul_pow,weight_sq,weight_sq]; norm_num]
  have pair : (c 2).re = -(c (-2)).re := by
    have re := congrArg Complex.re h.two
    norm_num [Complex.mul_re] at re
    linarith
  have a := Complex.abs_re_le_norm (c (-2))
  have b := Complex.abs_re_le_norm (c 2)
  rw [pair,abs_neg] at b
  rw [weight_neg] at high
  have s := cap {-2,2,-3}
  norm_num [Finset.sum_insert,weight_neg] at s
  apply le_of_mul_le_mul_left _ (weight_pos 2)
  linarith only [s,mul_le_mul_of_nonneg_right high (norm_nonneg (c (-3))),
    mul_le_mul_of_nonneg_left (add_le_add a b) (weight_pos 2).le]

/-- A signed combination eliminates the unknown first derivative.
Both the work and the unused stock enter with favourable signs. -/
theorem price {a x y z : ℝ} (pos : 0 ≤ a) (loss : 4 ≤ a*y)
    (cap : 2*|x| + 5*|z| ≤ 20) :
    2*(-34*a+5+10*x-8*y-z) + 15*(4*a-1-x) ≤ -(1/4) := by
  have hy : 0 < y := pos_of_mul_pos_right (by linarith : 0 < a*y) pos
  have cost : 181/4 ≤ 8*a + 16*y := by nlinarith [sq_nonneg (a-2*y)]
  linarith [le_abs_self x,neg_le_abs z,abs_nonneg z]

theorem Centre.velocities (h : Centre c) :
    c 1 = -4 + I - c (-1) ∧ c 2 = -6*I - c (-2) := by
  rw [← h.one,← h.two]
  constructor <;> ring

theorem Centre.orders (h : Centre c) {a : ℝ} (left : c (-1) = -(a:ℂ)) :
    reading 1 c = 4*a-1-(c (-2)).re ∧
    reading 2 c = -34*a + 5 + 10*(c (-2)).re - 8*(c (-2)).im - (c (-3)).im := by
  norm_num [reading,order,terms,layer_step,layer_zero,h.start,h.velocities.1,h.velocities.2,
    left,Complex.mul_re,Complex.mul_im]
  constructor <;> ring

end Contact
end
end APulso.Interference.Cosine
