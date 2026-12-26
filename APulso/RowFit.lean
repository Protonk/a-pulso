import APulso.CurrentWindow

/-! A real tridiagonal evolution on a half-line. Column k starts in
row k. Only leading finite blocks will be inverted, even when the
evolution itself has infinitely many rows. -/

namespace APulso.Slice.Exact
open Set
noncomputable section

abbrev Trace := ℕ → ℝ → ℝ
abbrev Columns := ℕ → Trace

structure Rates where
  lower : Trace
  diagonal : Trace
  upper : Trace
  coupled : ∀ i t, 0 < t → upper i t ≠ 0

structure Evolves (A : Rates) (u : Trace) : Prop where
  cont : ∀ i, ContinuousOn (u i) (Ici 0)
  law : ∀ i t, 0 < t → HasDerivAt (u i)
    (A.lower i t * u (i-1) t + A.diagonal i t * u i t + A.upper i t * u (i+1) t) t

/-- The finite sections are those of the full evolution. -/
structure Frame (A : Rates) (U : Columns) : Prop where
  col : ∀ k, Evolves A (U k)
  init : ∀ k i, U k i 0 = if i = k then 1 else 0
  kernel : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ x : Fin n → ℝ,
    (∀ i : Fin n, ∑ k : Fin n, U k.val i.val t * x k = 0) → ∀ k, x k = 0

/-- A zero of one derivative gives a zero of the next function. -/
structure Transfer (f : Trace) : Prop where
  cont : ∀ j, ContinuousOn (f j) (Ici 0)
  diff : ∀ j t, 0 < t → DifferentiableAt ℝ (f j) t
  step : ∀ j t, 0 < t → deriv (f j) t = 0 → f (j+1) t = 0

end
end APulso.Slice.Exact
