import Water.Touch

/-! The control is another strip in the same pool. Its three depths
enter the transverse sweep after the first sweep. The two outer fluxes
are signed in grid order. No symmetry of the rest of the pool is needed. -/

namespace Water.Mirror
open Water.Touch
noncomputable section

section Preparation
variable {α : Type} {p q : ℕ → ℤ → ℤ → α}

/-- Index both patches relative to their own centres. A shared update on a
3 × 3 stencil suffices. One nearest-neighbour sweep in each direction,
in either order, has this dependence when the hand acts pointwise with
matching parameters and the tick has a single common time step. -/
def SharedTicks (p q : ℕ → ℤ → ℤ → α) (ticks : ℕ) (w h : ℤ) : Prop :=
  ∀ t : ℕ, t < ticks → ∀ i j : ℤ, |i| ≤ w - t - 1 → |j| ≤ h - t - 1 →
    (∀ x y : ℤ, |x| ≤ 1 → |y| ≤ 1 → p t (i+x) (j+y) = q t (i+x) (j+y)) →
      p (t+1) i j = q (t+1) i j

/-- Each accepted pair of sweeps costs one cell on each edge. -/
theorem propagate {ticks : ℕ} {w h : ℤ}
    (initial : ∀ i j : ℤ, |i| ≤ w → |j| ≤ h → p 0 i j = q 0 i j)
    (shared : SharedTicks p q ticks w h) :
    ∀ t : ℕ, t ≤ ticks → ∀ i j : ℤ, |i| ≤ w - t → |j| ≤ h - t → p t i j = q t i j := by
  intro t
  induction t with
  | zero => intro _; simpa using initial
  | succ t ih =>
    intro ht i j hi hj
    apply shared t ht i j (by omega) (by omega)
    intro x y hx hy
    apply ih (by omega)
    · exact (abs_add_le i x).trans (by omega)
    · exact (abs_add_le j y).trans (by omega)

/-- In the paired preparation a 17 × 15 patch leaves a 5 × 3 patch.
Centre each rectangle on the observed strip, one row ahead of the station. -/
theorem six_ticks
    (initial : ∀ i j : ℤ, |i| ≤ 8 → |j| ≤ 7 → p 0 i j = q 0 i j)
    (shared : SharedTicks p q 6 8 7) :
    ∀ i j : ℤ, |i| ≤ 2 → |j| ≤ 1 → p 6 i j = q 6 i j := by
  simpa using propagate initial shared 6 le_rfl

end Preparation

/-- The internal fluxes cancel. All quantities describe the actual tick,
including the common ratio of its duration to the mesh spacing. -/
theorem balance (a b c ratio left x y right : ℝ) :
    strip a b c ratio left x y right = a + b + c + ratio * (left - right) := by
  unfold strip update
  ring

/-- Write the arriving depths on the probe side as the unperturbed
a, b, c plus a first-sweep rise at b. The condition is necessary and
sufficient for the measured difference to give exactly that rise. -/
theorem control_iff (a b c A B C ratio left x y right L X Y R rise : ℝ) :
    strip a (b + rise) c ratio left x y right - strip A B C ratio L X Y R = rise ↔
      a + b + c + ratio * (left - right) = A + B + C + ratio * (L - R) := by
  rw [balance, balance]
  constructor <;> intro h <;> linarith

/-- Translated patches have the same signed outside fluxes. The first
sweep changes just the incoming face of the central cell in the strip. -/
theorem translated (a b c ratio left right x y X Y outgoing q q' : ℝ) :
    strip a (update b ratio q' outgoing) c ratio left x y right -
      strip a (update b ratio q outgoing) c ratio left X Y right = ratio * (q'-q) :=
  strip_gap a b c ratio left right X Y x y outgoing q q'

/-- A reflection across the transverse coordinate reverses the face
order and negates the normal momenta. -/
theorem reflected_flux (b B speed h H : ℝ) :
    massFlux (-B) (-b) speed H h = -massFlux b B speed h H := by
  unfold massFlux
  ring

theorem reversed (a b c ratio left right x y X Y outgoing q q' : ℝ) :
    strip a (update b ratio q' outgoing) c ratio left x y right -
      strip c (update b ratio q outgoing) a ratio (-right) X Y (-left) = ratio * (q'-q) := by
  rw [balance, balance]
  unfold update
  ring

/-- Add the mismatch of the entering sums and the scaled mismatch of
net inflows to the meter allowance in the touch certificate. -/
theorem control_error {a b c A B C ratio left x y right L X Y R rise z η δ φ : ℝ}
    (hr : 0 ≤ ratio)
    (meter : |z - (strip a (b + rise) c ratio left x y right -
        strip A B C ratio L X Y R)| ≤ η)
    (depths : |(a + b + c) - (A + B + C)| ≤ δ)
    (faces : |(left - right) - (L - R)| ≤ φ) :
    |z - rise| ≤ η + (δ + ratio * φ) := by
  rw [balance, balance] at meter
  let e := z - ((a + (b + rise) + c + ratio * (left - right)) -
    (A + B + C + ratio * (L - R)))
  have id : z - rise = e + ((a + b + c - (A + B + C)) +
      ratio * ((left - right) - (L - R))) := by unfold e; ring
  rw [id]
  refine (abs_add_le _ _).trans (add_le_add meter ((abs_add_le _ _).trans ?_))
  rw [abs_mul, abs_of_nonneg hr]
  exact add_le_add depths (mul_le_mul_of_nonneg_left faces hr)

/-- Unit depths throughout, identical strip, different momentum just
outside its left face. Even the speed at that face can be common. -/
theorem equal_depths_insufficient (ratio speed : ℝ) (hr : 0 < ratio) :
    strip 1 1 1 ratio (massFlux 1 0 speed 1 1) 0 0 0 ≠
      strip 1 1 1 ratio (massFlux (-1) 0 speed 1 1) 0 0 0 := by
  rw [balance, balance]
  unfold massFlux
  linarith

end
end Water.Mirror
