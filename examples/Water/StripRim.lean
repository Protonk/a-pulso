import Water.StripContact
import Water.StripSpeed
import Mathlib.Tactic.FinCases

/-! Two sealed strips with matching readings before and after the same
impulse. Their elevations first differ at the third generator power.
All additional odd modes start at rest. -/

namespace Water.StripRim
open Real Strip StripContact StripSpeed
noncomputable section

/-- The index of the first cosine among five or more odd modes. -/
def first (n : ℕ) := Fin.castAdd n (0 : Fin 5)

/-- The first mode has speed a. Taking s = ±1 gives the two preparations. -/
def launch (n : ℕ) (a s : ℝ) : State (Fin (5+n)) :=
  (0, Fin.append ![a, 0.6*s, s, -0.7*s, -0.9*s] (0 : Fin n → ℝ))

theorem first_speed (n : ℕ) (a s : ℝ) : (launch n a s).2 (first n) = a := by
  simp [launch, first]

theorem kick_launch (n : ℕ) (a s J : ℝ) :
    kick (launch n a s) (first n) J = launch n (a+J) s := by
  refine Prod.ext rfl (funext (Fin.addCases (fun i => ?_) fun i => ?_))
  · fin_cases i <;> simp [kick, launch, first, Fin.ext_iff]
  · have h : Fin.natAdd 5 i ≠ first n := by
      simp [first, Fin.ext_iff]
    simp [kick, h, launch]

variable {N : ℕ}

def surface (v : State (Fin N)) := ∑ i, v.2 i

def mean (v : State (Fin N)) := ∑ i, depthMean i * v.2 i

/-- Average over the upper half, using the same weights as the strip reader. -/
def upper (v : State (Fin N)) :=
  ∑ i, StripDepth.weight sin ((2*(i.val:ℝ)+1)*π/2) (1/2) * v.2 i

def lower (v : State (Fin N)) := 2 * mean v - upper v

theorem surface_launch (n : ℕ) (a s : ℝ) : surface (launch n a s) = a := by
  simp [surface, launch, Fin.sum_univ_add, Fin.sum_univ_five]
  ring

theorem energy_launch (n : ℕ) (a s : ℝ) :
    energy 1.12 9.81 (launch n a s) = 0.28 * (a^2 + 2.66*s^2) := by
  simp [energy, launch, Fin.sum_univ_add, Fin.sum_univ_five]
  ring

theorem mean_launch (n : ℕ) (a s : ℝ) : mean (launch n a s) = 2*a/π := by
  simp only [mean, depthMean, StripDepth.odd_weight]
  simp [launch, Fin.sum_univ_add, Fin.sum_univ_five]
  norm_num
  field_simp
  ring

theorem upper_launch (n : ℕ) (a s : ℝ) : upper (launch n a s) = 2*√2*a/π := by
  have eq (j : ℝ) : StripDepth.weight sin (j*π/2) (1/2) = sin (j*π/4)/(j*π/4) := by
    rw [StripDepth.weight, show j*π/2*(1/2) = j*π/4 by ring]
  have third : sin (3*π/4) = √2/2 := by
    rw [show 3*π/4 = π-π/4 by ring, sin_pi_sub, sin_pi_div_four]
  have fifth : sin (5*π/4) = -(√2/2) := by
    rw [show 5*π/4 = π/4+π by ring, sin_add_pi, sin_pi_div_four]
  have seventh : sin (7*π/4) = -(√2/2) := by
    rw [show 7*π/4 = 3*π/4+π by ring, sin_add_pi, third]
  have ninth : sin (9*π/4) = √2/2 := by
    rw [show 9*π/4 = π/4+2*π by ring, sin_add_two_pi, sin_pi_div_four]
  simp only [upper, eq]
  simp [launch, Fin.sum_univ_add, Fin.sum_univ_five]
  norm_num [sin_pi_div_four, third, fifth, seventh, ninth]
  field_simp
  ring

/-- The two preparations have the same observable data in this experiment. -/
def agrees {n : ℕ} (u v : State (Fin (5+n))) : Prop :=
  u.1 = v.1 ∧ u.2 (first n) = v.2 (first n) ∧ surface u = surface v ∧
  mean u = mean v ∧ upper u = upper v ∧ lower u = lower v ∧
  energy 1.12 9.81 u = energy 1.12 9.81 v

theorem same_readings (n : ℕ) (a : ℝ) :
    agrees (launch n a 1) (launch n a (-1)) := by
  refine ⟨rfl, ?_⟩
  simp [first_speed, surface_launch, mean_launch, upper_launch, lower, energy_launch]

/-- The first-mode impulse costs the same work in both strips.
Their common final energy supplies the cap for StripSpeed.elevation_error. -/
theorem same_kick (n : ℕ) :
    let u := launch n 0 1
    let v := launch n 0 (-1)
    let x := kick u (first n) 1.56
    let y := kick v (first n) 1.56
    agrees u v ∧ agrees x y ∧
    energy 1.12 9.81 x - energy 1.12 9.81 u = 0.681408 ∧
    energy 1.12 9.81 y - energy 1.12 9.81 v = 0.681408 ∧
    energy 1.12 9.81 x = 1.426208 ∧ energy 1.12 9.81 y = 1.426208 := by
  dsimp only
  rw [kick_work, kick_work]
  simp only [kick_launch, first_speed, energy_launch, same_readings]
  norm_num [kickWork]

theorem difference (n : ℕ) (a : ℝ) :
    launch n a 1 - launch n a (-1) = launch n 0 2 := by
  refine Prod.ext (sub_self _) (funext (Fin.addCases (fun i => ?_) fun i => ?_))
  · fin_cases i <;> simp [launch] <;> ring
  · simp [launch]

/-- Generator at the width, depth, gravity and mixing used by the sealed strip. -/
def L : State (Fin N) →L[ℝ] State (Fin N) :=
  generator 1.12 9.81 (π/5) depthMean (modeDecay 0.09)

private def rate (u : Fin N → ℝ) :=
  -1.12 * ∑ i, (π/5 * depthMean i) * u i

private def damping (u : Fin N → ℝ) := fun i => -(modeDecay 0.09 i * u i)

private theorem flat (u : Fin N → ℝ) :
    L (0,u) = (rate u, damping u) := by
  simp [L, generator_apply, rate, mul_assoc, Finset.mul_sum]
  rfl

/-- Subtracting the negative preparation from the positive gives zero
elevation difference through the second power of the strip generator. -/
theorem height_powers (n : ℕ) (a : ℝ) :
    let d := launch n a 1 - launch n a (-1)
    d.1 = 0 ∧ (L d).1 = 0 ∧ (L (L d)).1 = 0 ∧ (L (L (L d))).1 = 2.22953472 := by
  let u := (launch n 0 2).2
  have values : rate u = 0 ∧ rate (damping u) = 0 ∧
      rate (damping (damping u)) = 2.22953472 := by
    simp only [rate, depthMean, odd_coupling (by norm_num : (0:ℝ) < 5)]
    simp [damping, modeDecay, StripDepth.resistance, u, launch,
      Fin.sum_univ_add, Fin.sum_univ_five]
    norm_num
  dsimp only
  rw [difference, show launch n 0 2 = (0,u) from rfl, flat, values.1, flat, values.2.1,
    flat, values.2.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The generator powers are the actual derivatives at launch of the
elevation difference in the two sealed motions. -/
theorem height_derivatives (n : ℕ) (a : ℝ) :
    let A := fun t : ℝ =>
      (flow 1.12 9.81 (π/5) depthMean (modeDecay 0.09) t (launch n a 1)).1 -
      (flow 1.12 9.81 (π/5) depthMean (modeDecay 0.09) t (launch n a (-1))).1
    A 0 = 0 ∧ deriv A 0 = 0 ∧ deriv (deriv A) 0 = 0 ∧
      deriv (deriv (deriv A)) 0 = 2.22953472 := by
  intro A
  let F := flow 1.12 9.81 (π/5) (@depthMean (5+n)) (modeDecay 0.09)
  let X := fun t => F t (launch n a 1) - F t (launch n a (-1))
  have h (t) : HasDerivAt X (L (X t)) t := by
    dsimp only [X]
    rw [map_sub]
    exact (flow_deriv ..).sub (flow_deriv ..)
  have h' (t) : HasDerivAt (fun s => L (X s)) (L (L (X t))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (h t)
  have h'' (t) : HasDerivAt (fun s => L (L (X s))) (L (L (L (X t)))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (h' t)
  have d : deriv A = fun t => (L (X t)).1 := funext fun t => (rows (h t)).1.deriv
  have dd : deriv (deriv A) = fun t => (L (L (X t))).1 := by
    rw [d]
    exact funext fun t => (rows (h' t)).1.deriv
  rw [dd, d, (rows (h'' 0)).1.deriv]
  simpa only [A, X, F, flow_zero, Prod.fst_sub] using height_powers n a

end
end Water.StripRim
