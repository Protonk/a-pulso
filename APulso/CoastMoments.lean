import APulso.CoastTrace
import APulso.CoastIntegral

/-! Any positive interval of coefficient readings after a horizon
determines all odd exponential moments before the horizon. -/

namespace APulso.Nine
open Set MeasureTheory

/-- The first n+2 measured coefficient traces determine the odd
exponential moment of index n on the preceding interval. -/
theorem coast_moment_of_finite_trace {h : ℝ → ℝ} {s H J : ℝ} (ch : Continuous h)
    (HJ : H < J) (n : ℕ)
    (quiet : ∀ l ≤ n+1, ∀ t ∈ Icc H J, order h s (2*l) 1 t = 0) :
    (∫ t in s..H, Real.exp (-(2*(n:ℝ)+1)*(t-s)) * h t) = 0 :=
  odd_moment_of_near_orders ch n fun k m bound =>
    coast_trace_through ch HJ n quiet k m bound H (left_mem_Icc.mpr HJ.le)

/-- A common unforced coast is one application. Even a common trace
during continued forcing is enough, provided the coefficients are
taken about the same starting time. -/
theorem coast_moments {h : ℝ → ℝ} {s H J : ℝ} (ch : Continuous h) (HJ : H < J)
    (quiet : ∀ n : ℕ, ∀ t ∈ Icc H J, order h s (2*n) 1 t = 0) (n : ℕ) :
    (∫ t in s..H, Real.exp (-(2*(n:ℝ)+1)*(t-s)) * h t) = 0 :=
  coast_moment_of_finite_trace ch HJ n fun l _ => quiet l

end APulso.Nine
