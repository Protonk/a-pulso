import Water.Sweep

/-! Internal face transfers on four unit squares. The moment of an
external wall force is kept separate. The energy screen below acts on
one pair and one velocity component at a time. -/

namespace Water.Remap
section Arithmetic
variable {R : Type} [Add R] [Sub R] [Mul R]

def twist (x₀ x₁ y₀ y₁ : R) := (x₀ + x₁) - (y₀ + y₁)
def power (l r x₀ x₁ : R) := (r - l) * (x₀ + x₁)

/-- Tangential kinetic energy change after moving t*q units of water
and t*f units of tangential momentum between unit masses. -/
def cost [Div R] [OfNat R 1] [OfNat R 2] (t q l r f : R) :=
  ((l - t*f)*(l - t*f)/(1 - t*q) + (r + t*f)*(r + t*f)/(1 + t*q) - (l*l + r*r))/2

end Arithmetic

open Touch Sweep
noncomputable section

/-- Left column (u,v), right column (-u,-v), repeated in both rows.
Unit depth, identical halves. Equal depth removes the speed term. -/
theorem water (u v a b c d : ℝ) :
    massFlux u (-u) a 1 1 = 0 ∧ massFlux u (-u) b 1 1 = 0 ∧
    massFlux v v c 1 1 = v ∧ massFlux (-v) (-v) d 1 1 = -v := by
  unfold massFlux
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Choosing the common velocity on constant pairs suffices.
Each tangent call accounts for one half. -/
theorem forced (u v : ℝ) (choose : ℝ → ℝ → ℝ → ℝ)
    (same : ∀ q w, choose q w w = w) :
    twist (2*tangent choose 0 1 1 v (-v)) (2*tangent choose 0 1 1 v (-v))
      (2*tangent choose v 1 1 u u) (2*tangent choose (-v) 1 1 (-u) (-u)) =
      -2*u*v := by
  simp only [twist, tangent, div_one, same]
  ring

/-- Keep the Y fluxes and allow arbitrary transverse stresses across
the still X faces. Reversing both velocities changes the sign of
the power required to cancel the turn. -/
theorem price (u v x₀ x₁ : ℝ) (balance : twist x₀ x₁ (u*v) (u*v) = 0) :
    power v (-v) x₀ x₁ = -4*u*v^2 := by
  unfold twist at balance
  rw [power, sub_eq_zero.mp balance]
  ring

theorem still (t f : ℝ) :
    cost t 0 (-1) 1 f = 2*t*f + (t*f)^2 := by
  simp only [cost, mul_zero, sub_zero, add_zero, div_one]
  ring

theorem moving {t : ℝ} (ht : 0 < t) (hs : t < 1) (f : ℝ) :
    cost t 1 1 1 f = (t*(f-1))^2 / (1-t^2) ∧
    cost t (-1) (-1) (-1) f = (t*(f-1))^2 / (1-t^2) := by
  have a : 0 < 1 - t := by linarith
  have b : 0 < 1 + t := by linarith
  have c : 0 < 1 - t^2 := by nlinarith
  unfold cost
  simp only [mul_neg, mul_one, sub_neg_eq_add, ← sub_eq_add_neg]
  constructor <;> field_simp <;> ring

/-- No four arbitrary fluxes pass all four isolated energy tests
while cancelling the internal turn. This does not assert energy
growth for a complete step of the water solver. -/
theorem obstruction {t : ℝ} (ht : 0 < t) (hs : t < 1)
    (x₀ x₁ y₀ y₁ : ℝ)
    (a : cost t 0 (-1) 1 x₀ ≤ 0) (b : cost t 0 (-1) 1 x₁ ≤ 0)
    (c : cost t (-1) (-1) (-1) y₀ ≤ 0) (d : cost t 1 1 1 y₁ ≤ 0) :
    twist x₀ x₁ y₀ y₁ ≤ -2 := by
  have stop (x : ℝ) (h : cost t 0 (-1) 1 x ≤ 0) : x ≤ 0 := by
    rw [still] at h
    by_contra! hx
    exact (not_lt.mpr h) (by positivity)
  have flow (y : ℝ) (h : (t*(y-1))^2 / (1-t^2) ≤ 0) : y = 1 := by
    have pos : 0 < 1 - t^2 := by nlinarith
    have eq : (t*(y-1))^2 = 0 := by
      have := (div_le_iff₀ pos).mp h
      nlinarith [sq_nonneg (t*(y-1))]
    have z : t*(y-1) = 0 := sq_eq_zero_iff.mp eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ht.ne')
  rw [(moving ht hs y₀).2] at c
  rw [(moving ht hs y₁).1] at d
  rw [twist, flow y₀ c, flow y₁ d]
  linarith [stop x₀ a, stop x₁ b]

end
end Water.Remap
