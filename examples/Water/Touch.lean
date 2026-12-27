import Water.Station

/-! A test with two copies of the water. Measure the sum of three depths
after one pair of sweeps. Only the upstream cell at their common face
receives a direct impulse in the part of the stroke that reaches this row.
The hypotheses are local. Real arithmetic here does not check that a
particular browser tick or sensor meets them. -/

namespace Water.Touch
open APulso Real
noncomputable section

section Arithmetic
variable {R : Type} [Add R] [Sub R] [Mul R] [Div R]

-- Shared with the ordinary pool.
def impulse (strength target current norm : R) :=
  strength * (target - current) / norm

def massFlux [OfNat R 2] (b B speed h H : R) :=
  (b + B - speed * (H-h)) / 2

def update (depth ratio incoming outgoing : R) :=
  depth + ratio * (incoming - outgoing)

-- Used by the optional observer alone.
def signal [OfNat R 2] (ratio h rise : R) := 2 * rise / (ratio * h)

def distortion [OfNat R 1] (k h jump error : R) :=
  (error + (1+k) * jump) / h

def recover (k target gain m reading : R) :=
  (target - m - reading / gain) / k

def radius [OfNat R 1] (absolute : R → R) (k gain eps noise reading meanError : R) :=
  ((eps * absolute reading + noise) / (1-eps) / gain + meanError) / k
end Arithmetic

/-- A stroke along either orientation of the measurement axis.
The gain is strength/norm and the requested velocity is signed. -/
theorem directed (strength target norm m s k dir : ℝ) (unit : dir^2 = 1) :
    dir * impulse strength target (dir * (m + k*s)) norm =
      strength / norm * (dir*target - m - k*s) := by
  unfold impulse
  ring_nf
  rw [unit]
  ring

/-- Fluxes inside a three-cell strip disappear when the transverse
sweep is summed. Only the two outside faces must agree across copies. -/
def strip (a b c ratio left x y right : ℝ) :=
  update a ratio left x + update b ratio x y + update c ratio y right

theorem strip_gap (a b c ratio left right x y x' y' outgoing q q' : ℝ) :
    strip a (update b ratio q' outgoing) c ratio left x' y' right -
    strip a (update b ratio q outgoing) c ratio left x y right = ratio * (q'-q) := by
  unfold strip update
  ring

/-- The neighbouring speed and gravity term are common. The maximum
can change sides during the stroke. -/
def speed (m s gravity other : ℝ) := max (|m| + |s| + gravity) other

theorem speed_change (m s gravity other k u : ℝ) (hk : 0 ≤ k) :
    |speed (m+u) (s+k*u) gravity other - speed m s gravity other| ≤
      (1+k) * |u| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [add_sub_add_right_eq_sub, add_sub_add_comm, add_mul, one_mul]
  apply (abs_add_le _ _).trans
  have rev (a b : ℝ) : abs (|a+b| - |a|) ≤ |b| := by
    rw [abs_le]
    have h := abs_add_le (a+b) (-b)
    rw [add_neg_cancel_right, abs_neg] at h
    constructor
    · linarith
    · linarith [abs_add_le a b]
  simpa only [abs_mul, abs_of_nonneg hk] using add_le_add (rev m u) (rev s (k*u))

/-- The rise is a sum of signed depth differences across the next row.
This definition is the right side of strip_gap at the touched face. -/
def rise (ratio h H m s B gravity other k u : ℝ) :=
  ratio * (massFlux (h*(m+u)) B (speed (m+u) (s+k*u) gravity other) h H -
    massFlux (h*m) B (speed m s gravity other) h H)

theorem face (ratio h H m s B gravity other k u : ℝ) :
    2 * rise ratio h H m s B gravity other k u =
    ratio * (h*u - (speed (m+u) (s+k*u) gravity other -
      speed m s gravity other) * (H-h)) := by
  unfold rise massFlux
  ring

theorem jump_bound {h H h₀ H₀ err : ℝ}
    (near : |h-h₀| ≤ err) (far : |H-H₀| ≤ err) :
    |H-h| ≤ |H₀-h₀| + 2*err := by
  rw [abs_le] at near far ⊢
  constructor <;> linarith [le_abs_self (H₀-h₀), neg_le_abs (H₀-h₀)]

/-- Allow uncertainty in the starting depth and the measured rise.
The jump and all tolerances are upper bounds, in length units. -/
theorem signal_error {ratio h H m s B gravity other k u h₀ jump err z η : ℝ}
    (hr : 0 < ratio) (hh : 0 < h₀) (hk : 0 ≤ k)
    (depth : |h - h₀| ≤ err) (slope : |H-h| ≤ jump)
    (meter : |z - rise ratio h H m s B gravity other k u| ≤ η) :
    |signal ratio h₀ z - u| ≤
      distortion k h₀ jump err * |u| + signal ratio h₀ η := by
  let t := rise ratio h H m s B gravity other k u
  let v := speed (m+u) (s+k*u) gravity other - speed m s gravity other
  have pos : 0 < ratio * h₀ := by positivity
  have id : 2*t = ratio * (h*u - v*(H-h)) := face _ _ _ _ _ _ _ _ _ _
  have decomp : (signal ratio h₀ z - u) * (ratio*h₀) =
      2 * (z-t) + ratio * ((h-h₀)*u + -(v*(H-h))) := by
    unfold signal
    rw [sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith
  have visc : |v| ≤ (1+k)*|u| := speed_change _ _ _ _ _ _ hk
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [← abs_of_pos pos, ← abs_mul, decomp, abs_of_pos pos]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_mul, abs_of_pos hr]
  calc
    _ ≤ 2 * η + ratio * (err * |u| + (1+k) * |u| * jump) := by
      refine add_le_add (mul_le_mul_of_nonneg_left meter (by norm_num))
        (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hr.le)
      rw [abs_neg, abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right depth (abs_nonneg _))
        (mul_le_mul visc slope (abs_nonneg _) (by positivity))
    _ = _ := by unfold distortion signal; field_simp; ring

/-- Move the unknown error on the right to the left. The result
uses the observed reading and the noise allowance alone. -/
theorem close {u r eps noise : ℝ} (he : 0 ≤ eps) (hs : eps < 1)
    (h : |r - u| ≤ eps * |u| + noise) :
    |r - u| ≤ (eps * |r| + noise) / (1-eps) := by
  have a := abs_add_le r (u-r)
  rw [add_sub_cancel, abs_sub_comm u] at a
  apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
  linarith [mul_le_mul_of_nonneg_left a he]

theorem null_iff {u r eps : ℝ} (he : 0 ≤ eps) (hs : eps < 1)
    (h : |r - u| ≤ eps * |u| + 0) : r = 0 ↔ u = 0 := by
  constructor
  · intro z
    have e := close he hs h
    simpa [z] using e
  · intro z
    simpa [z] using h

/-- A velocity asked of the hand can test any proposed contrast.
When the request is exactly balanced the response must vanish. -/
theorem balanced {r m s proposed gain k eps : ℝ} (hg : 0 < gain) (hk : 0 < k)
    (he : 0 ≤ eps) (hs : eps < 1)
    (h : let u := gain * ((m + k*proposed) - m - k*s)
         |r-u| ≤ eps * |u| + 0) :
    r = 0 ↔ proposed = s := by
  rw [null_iff he hs h]
  simp [hg.ne', sub_eq_zero, hk.ne']

/-- A noisy test also supplies a radius for a new estimate. The actual
signed target need not coincide with the one originally requested. -/
theorem certificate {target gain k s m m₀ r eps noise μ : ℝ}
    (hg : 0 < gain) (hk : 0 < k) (he : 0 ≤ eps) (hs : eps < 1)
    (mean : |m - m₀| ≤ μ)
    (obs : let u := gain * (target - m - k*s)
           |r-u| ≤ eps * |u| + noise) :
    |s - recover k target gain m₀ r| ≤ radius abs k gain eps noise r μ := by
  let u := gain * (target - m - k*s)
  have e : |r-u| ≤ _ := close he hs obs
  have id : s - recover k target gain m₀ r = ((r-u)/gain + (m₀-m))/k := by
    unfold recover
    dsimp [u]
    field_simp
    ring
  rw [id, abs_div, abs_of_pos hk, radius]
  apply div_le_div_of_nonneg_right _ hk.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm m₀, abs_div, abs_of_pos hg]
  exact add_le_add (div_le_div_of_nonneg_right e hg.le) mean

open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Water.Station

/-- The mean channel pays exactly π/2 in negative-order size per unit
velocity. The two amplitude contributions have opposite signs. -/
theorem mean_size (u : ℝ) :
    minusOne (state (u,0)).val = π / 2 * |u| := by
  let c := √2 / 4 * tilt (√2)
  have h₁ : 1 < √2 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg (2:ℝ)]
  have hc : 0 ≤ c := by unfold c tilt; exact mul_nonneg (by positivity) (by linarith)
  have hl : 0 ≤ 1 - c := by unfold c tilt; nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have co : amplitudes u 0 = (π/2 * (1-c)*u, -(3*π/2*c)*u) := by
    simp only [amplitudes, reconstruct, c]
    ring_nf
  rw [state, co, Column.profile_size]
  simp only [abs_mul, abs_neg, abs_of_nonneg hl, abs_of_nonneg hc,
    abs_of_pos (by positivity : 0 < π/2), abs_of_pos (by positivity : 0 < 3*π/2)]
  ring

def price {R : Type} [Mul R] [Div R] [Add R] [OfNat R 2] [OfNat R 3] [OfNat R 4]
    (pi rootTwo meanError contrastError : R) :=
  3 * (pi/2) * meanError + 3 * pi * (rootTwo/4) * contrastError

/-- Apply to the measured mean and the output of certificate. The same
price works for every common library program. -/
theorem payoff_bound (cs : List Instruction) {m m₀ s s₀ μ σ : ℝ}
    (mean : |m-m₀| ≤ μ) (contrast : |s-s₀| ≤ σ) :
    |payoff cs (state (m,s)) - payoff cs (state (m₀,s₀))| ≤ price π (√2) μ σ := by
  have diff : (state (m,s)).val - (state (m₀,s)).val = (state (m-m₀,0)).val := by
    have h := congrArg Subtype.val (state_add (m₀,s) (m-m₀,0))
    simp only [addKick, Prod.mk_add_mk, add_zero, add_sub_cancel] at h
    rw [← h, add_sub_cancel_left]
  apply (abs_sub_le _ (payoff cs (state (m₀,s))) _).trans
  unfold price
  apply add_le_add
  · apply (payoff_lipschitz cs _ _).trans
    rw [diff, mean_size, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left mean (by positivity)
  · exact (contrast_bound cs _ _ _).trans (mul_le_mul_of_nonneg_left contrast (by positivity))

/-- If two runs give one record, a radius computed only from that record
must cover at least half their separation. Applies to rounded records too. -/
theorem indistinguishable {Run Obs : Type} (see : Run → Obs) (value : Run → ℝ)
    (guess budget : Obs → ℝ) (valid : ∀ x, |value x - guess (see x)| ≤ budget (see x))
    {x y : Run} (e : see x = see y) :
    |value x - value y| / 2 ≤ budget (see x) := by
  have hy := valid y
  rw [← e, abs_sub_comm] at hy
  linarith [abs_sub_le (value x) (guess (see x)) (value y), valid x]

end
end Water.Touch
