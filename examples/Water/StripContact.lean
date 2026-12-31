import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Water.Strip
import APulso.SignedOverlap

/-! A dated exchange with a fixed receiver. The receiver determines both
the velocity reading used for work and the angular impulse the water takes.
The last section follows a point in a single horizontal sine field. -/

namespace Water.StripContact

section Arithmetic
variable {R : Type}

/-- Signed work on a mode with velocity change J. -/
def kickWork [Add R] [Mul R] [Div R] [OfNat R 2] (H U J : R) :=
  H/2 * J * (U + J/2)

def slip [Sub R] [Mul R] (B Ω c : R) := B * Ω - c

def response [Add R] [Mul R] [Div R] (I B G : R) := G + B * B / I

def impulse [Mul R] [Div R] (γ speed gain : R) := γ * speed / gain

def velocityChange [Mul R] [Div R] [OfNat R 2] (H P : R) := 2 * P / H

def rotorSpeed [Sub R] [Mul R] [Div R] (I B Ω P : R) := Ω - B * P / I

def contactLoss [Sub R] [Mul R] [Div R] [OfNat R 1] [OfNat R 2] (P speed γ : R) :=
  P * speed * (1 - γ/2)

end Arithmetic

noncomputable section

/-- G is the change in contact velocity per unit impulse,
and B the angular impulse received per unit impulse. -/
def transfer (I B G Ω c γ : ℝ) : ℝ := impulse γ (slip B Ω c) (response I B G)

def loss (I B G Ω c γ : ℝ) : ℝ :=
  γ * (1 - γ/2) * (B * Ω - c)^2 / (G + B^2 / I)

theorem loss_nonneg {I G γ : ℝ} (hI : 0 < I) (hG : 0 < G) (strength : γ ∈ Set.Icc (0:ℝ) 1)
    (B Ω c : ℝ) : 0 ≤ loss I B G Ω c γ := by
  have hγ := strength.1
  have half : 0 ≤ 1 - γ/2 := by linarith [strength.2]
  unfold loss
  positivity

/-- The relative speed is multiplied by 1−γ. Work on the water plus
the change in rotor energy accounts for exactly the stated loss. -/
theorem rotor {I G : ℝ} (hI : 0 < I) (hG : 0 < G) (B Ω c γ : ℝ) :
    let P := transfer I B G Ω c γ
    let Ω' := Ω - B * P / I
    B * P + I * (Ω' - Ω) = 0 ∧
    B * Ω' - (c + G * P) = (1 - γ) * (B * Ω - c) ∧
    P * (c + G * P / 2) + I * (Ω'^2 - Ω^2) / 2 = -loss I B G Ω c γ := by
  have pos : 0 < G + B^2 / I := by positivity
  simp only [transfer, impulse, slip, response, ← sq, loss]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

section Receiver
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {M : LinearMap.BilinForm ℝ V}

/-- Pairing the velocity with the actual receiving direction d gives
the cross term of the water energy, including any modal projection. -/
theorem energy_apply (symm : M.IsSymm) (x d : V) (P : ℝ) :
    let y := x + P • d
    M y y / 2 - M x x / 2 = P * (M d x + M d d * P / 2) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symm.eq x d]
  ring

/-- Angular balance holds across the exchange itself. The subsequent
motion can have other torques, for example at reflecting walls. -/
theorem reciprocal (symm : M.IsSymm) (x d : V) (ang : V →ₗ[ℝ] ℝ) {I : ℝ}
    (hI : 0 < I) (hd : 0 < M d d) (Ω γ : ℝ) :
    let B := ang d
    let P := transfer I B (M d d) Ω (M d x) γ
    let y := x + P • d
    let Ω' := Ω - B * P / I
    ang y + I * Ω' = ang x + I * Ω ∧
    B * Ω' - M d y = (1 - γ) * (B * Ω - M d x) ∧
    M y y / 2 - M x x / 2 + I * (Ω'^2 - Ω^2) / 2 = -loss I B (M d d) Ω (M d x) γ := by
  intro B P y Ω'
  obtain ⟨balance, gap, work⟩ := rotor hI hd B Ω (M d x) γ
  refine ⟨?_, ?_, ?_⟩
  · rw [show ang y = ang x + P * B by simp [y, B]]
    change B * P + I * (Ω' - Ω) = 0 at balance
    linarith only [balance]
  · rw [show M d y = M d x + M d d * P by simp [y, mul_comm]]
    exact gap
  · rw [energy_apply symm x d P]
    exact work

end Receiver

section Mode
open Strip

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A signed change J in one vertical velocity coefficient, in m/s.
The surface coefficient and all other velocities stay fixed. -/
def kick (v : State ι) (i : ι) (J : ℝ) : State ι :=
  (v.1, Function.update v.2 i (v.2 i + J))

theorem kick_work (H g : ℝ) (v : State ι) (i : ι) (J : ℝ) :
    energy H g (kick v i J) - energy H g v = kickWork H (v.2 i) J := by
  have h : (∑ j, (kick v i J).2 j ^ 2) - (∑ j, v.2 j ^ 2) =
      (v.2 i + J)^2 - v.2 i ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [kick]
    · intro j _ hji
      simp [kick, hji]
    · simp
  unfold energy kickWork
  rw [sub_eq_iff_eq_add.mp h]
  change g * v.1 ^ 2 / 2 + _ - _ = _
  ring

/-- One modal rotor. Its prescribed lever pairs the water momentum
H Uᵢ/2 with the angular momentum I Ω of the rotor. -/
theorem mode_rotor {H I γ : ℝ} (hH : 0 < H) (hI : 0 < I) (strength : γ ∈ Set.Icc (0:ℝ) 1)
    (g B Ω : ℝ) (v : State ι) (i : ι) :
    let P := transfer I B (2/H) Ω (v.2 i) γ
    let v' := kick v i (velocityChange H P)
    let Ω' := rotorSpeed I B Ω P
    B * (H/2) * v'.2 i + I * Ω' = B * (H/2) * v.2 i + I * Ω ∧
    B * Ω' - v'.2 i = (1 - γ) * (B * Ω - v.2 i) ∧
    energy H g v' - energy H g v + I * (Ω'^2 - Ω^2) / 2 =
      -contactLoss P (slip B Ω (v.2 i)) γ ∧
    energy H g v' + I * Ω'^2 / 2 ≤ energy H g v + I * Ω^2 / 2 := by
  intro P v' Ω'
  have G : 0 < 2/H := by positivity
  obtain ⟨balance, gap, work⟩ := rotor hI G B Ω (v.2 i) γ
  have velocity : v'.2 i = v.2 i + (2/H) * P := by
    simp [v', kick, velocityChange, div_mul_eq_mul_div]
  have change : energy H g v' - energy H g v = P * (v.2 i + (2/H)*P/2) := by
    rw [kick_work H g v i (velocityChange H P)]
    unfold kickWork velocityChange
    field_simp
  have net : energy H g v' - energy H g v + I * (Ω'^2 - Ω^2) / 2 =
      -loss I B (2/H) Ω (v.2 i) γ := by rw [change]; exact work
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [velocity]
    change B * P + I * (Ω' - Ω) = 0 at balance
    have scale : H * (2/H) = 2 := by field_simp
    linarith only [balance, congrArg (fun z : ℝ => B * P * z) scale]
  · rw [velocity]
    exact gap
  · rw [net]
    unfold P transfer loss contactLoss impulse slip response
    ring
  · linarith only [net, loss_nonneg hI G strength B Ω (v.2 i)]

end Mode

private theorem twice_positive (x : ℝ) : 2 * max x 0 = |x| + x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

/-- A second kick before any intervening motion. Replacing both by the
net change preserves the signed work. The lost positive work is exactly
the signed overlap of the first work with the negative of the second. -/
theorem paired_work (H U J K : ℝ) :
    let a := kickWork H U J
    let b := kickWork H (U + J) K
    let c := kickWork H U (J + K)
    a + b = c ∧ max a 0 + max b 0 - max c 0 = APulso.SignedOverlap.term a (-b) := by
  intro a b c
  have eq : a + b = c := by unfold a b c kickWork; ring
  have cost := APulso.SignedOverlap.abs_sub_eq a (-b)
  rw [sub_neg_eq_add, abs_neg, eq] at cost
  exact ⟨eq, by linarith only [eq, cost, twice_positive a, twice_positive b, twice_positive c]⟩

section Path
open Real Set

/-- In the strip 0 ≤ kx ≤ π, S is the integrated amplitude of the
surface velocity since birth. Both walls are fixed. -/
def position (k x S : ℝ) : ℝ :=
  if k*x ∈ Ioo (0:ℝ) π then 2 * arctan (tan (k*x/2) * exp (k*S)) / k else x

variable {k x : ℝ}

theorem position_zero (hk : 0 < k) (x : ℝ) : position k x 0 = x := by
  by_cases hx : k*x ∈ Ioo (0:ℝ) π
  · rw [position, if_pos hx, mul_zero, exp_zero, mul_one,
      arctan_tan (by linarith [hx.1, pi_pos]) (by linarith [hx.2])]
    field_simp
  · exact if_neg hx

private theorem half_position (hk : 0 < k) (hx : k*x ∈ Ioo (0:ℝ) π) (S : ℝ) :
    k * position k x S / 2 = arctan (tan (k*x/2) * exp (k*S)) := by
  rw [position, if_pos hx]
  field_simp

private theorem half_tan_pos (hx : k*x ∈ Ioo (0:ℝ) π) :
    0 < tan (k*x/2) :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.1]) (by linarith [hx.2])

theorem position_mem (hk : 0 < k) (hx : k*x ∈ Ioo (0:ℝ) π) (S : ℝ) :
    k * position k x S ∈ Ioo (0:ℝ) π := by
  have half := half_position hk hx S
  have pos := arctan_pos.mpr (mul_pos (half_tan_pos hx) (exp_pos (k*S)))
  have upper := arctan_lt_pi_div_two (tan (k*x/2) * exp (k*S))
  constructor <;> linarith only [half, pos, upper]

theorem position_log (hk : 0 < k) (hx : k*x ∈ Ioo (0:ℝ) π) (S : ℝ) :
    log (tan (k * position k x S / 2)) = log (tan (k*x/2)) + k*S := by
  rw [half_position hk hx, tan_arctan, log_mul (half_tan_pos hx).ne' (exp_pos _).ne', log_exp]

/-- The signed integral determines the direction of travel in the interior. -/
theorem position_strictMono (hk : 0 < k) (hx : k*x ∈ Ioo (0:ℝ) π) :
    StrictMono (position k x) := by
  intro S T h
  simp only [position, if_pos hx]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (arctan_strictMono (mul_lt_mul_of_pos_left
      (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hk)) (half_tan_pos hx))) zero_lt_two) hk

/-- Arbitrary subdivisions give the same endpoint, even across reversals. -/
theorem position_add (hk : 0 < k) (x S T : ℝ) :
    position k (position k x S) T = position k x (S+T) := by
  by_cases hx : k*x ∈ Ioo (0:ℝ) π
  · rw [position, if_pos (position_mem hk hx S), half_position hk hx,
      tan_arctan, position, if_pos hx, mul_add, exp_add, mul_assoc]
  · simp [position, hx]

private theorem sine_double (y : ℝ) : sin (2 * arctan y) = 2*y / (1 + y^2) := by
  rw [sin_two_mul, sin_arctan, cos_arctan, mul_assoc, div_mul_div_comm, ← sq,
    sq_sqrt (by positivity)]
  ring

/-- The formula follows the moving point itself when velocity is
sin(kx) times a common amplitude. A one-sided derivative suffices. -/
theorem sine_path (hk : 0 < k) (hx : k*x ∈ Icc (0:ℝ) π) {S : ℝ → ℝ} {t U : ℝ} {s : Set ℝ}
    (hS : HasDerivWithinAt S U s t) :
    HasDerivWithinAt (fun r => position k x (S r)) (sin (k * position k x (S t)) * U) s t := by
  by_cases inside : k*x ∈ Ioo (0:ℝ) π
  · have d := (((hS.const_mul k).exp.const_mul (tan (k*x/2))).arctan.const_mul 2).div_const k
    have angle : k * position k x (S t) = 2 * arctan (tan (k*x/2) * exp (k * S t)) :=
      by linarith only [half_position hk inside (S t)]
    rw [angle, sine_double]
    simp only [position, if_pos inside]
    apply d.congr_deriv
    field_simp
  · have wall : k*x = 0 ∨ k*x = π := by
      rcases hx.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (hx.2.eq_or_lt.resolve_right fun h' => inside ⟨h, h'⟩)
    have fixed : sin (k*x) = 0 := by rcases wall with h | h <;> simp [h]
    simpa only [position, if_neg inside, fixed, zero_mul] using hasDerivWithinAt_const t s x

/-- At the surface each vertical cosine is one. Sum the velocity
coefficients of the strip flow before integrating from the birth date. -/
theorem flow_path {ι : Type*} [Fintype ι] (hk : 0 < k) (hx : k*x ∈ Icc (0:ℝ) π)
    (H g : ℝ) (b d : ι → ℝ) (v : Strip.State ι) (birth : ℝ) :
    let U := fun t => ∑ i, (Strip.flow H g k b d t v).2 i
    let X := fun t => position k x (∫ r in birth..t, U r)
    X birth = x ∧ ∀ t, HasDerivAt X (sin (k * X t) * U t) t := by
  intro U X
  have hc : Continuous U := by
    apply continuous_finsetSum
    intro i _
    exact continuous_iff_continuousAt.mpr fun t =>
      ((Strip.rows (Strip.flow_deriv H g k b d t v)).2 i).continuousAt
  refine ⟨by simp [X, position_zero hk], fun t => ?_⟩
  have hS : HasDerivAt (fun z => ∫ r in birth..z, U r) (U t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable birth t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact hasDerivWithinAt_univ.mp (sine_path hk hx hS.hasDerivWithinAt)

end Path

end
end Water.StripContact
