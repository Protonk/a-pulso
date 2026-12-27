import Water.Column

/-! The real interpretations below enter proofs. The same definitions,
with expressions for scalars, supply the Freeboard formulas in site/motion.js.
This does not certify floating-point evaluation. -/

namespace Water
variable {R : Type}

section Pool
def clock [Mul R] [Div R] (rate dt h : R) := rate * dt / (h*h)
def slow [Neg R] (exponential : R → R) (t : R) := exponential (-t)
def fast [Neg R] [Mul R] [OfNat R 9] (exponential : R → R) (t : R) :=
  exponential (-9*t)
def tilt [Sub R] [OfNat R 1] (rootTwo : R) := rootTwo - 1
def surfaceVelocity [Sub R] [Add R] [Mul R] [Div R] [OfNat R 1] [OfNat R 2]
    (pi rootTwo m s : R) := pi / 2 * (tilt rootTwo * m + rootTwo * s)
def middle [Add R] [Div R] [OfNat R 2] (a b : R) := (a+b)/2
def crossWeight [Sub R] [Mul R] [Div R] [OfNat R 4] (rootTwo a b : R) :=
  (a-b)*rootTwo/4

variable [Add R] [Mul R]
def contactBlend (k m s : R) := m + k*s
def meanStep (c d m s : R) := (c+d)*m + d*s
def shearStep [Sub R] (c d m s : R) := d*m + (c-d)*s
def flux (m s u v : R) := m*u + s*v
def work [Div R] [OfNat R 2] (impulse v norm dv : R) := impulse * (v + norm*dv/2)
def exchange [Sub R] [Div R] (absolute : R → R) (h m s excess : R) :=
  (h*s - excess*m)/(h + absolute excess)
end Pool

open APulso Real Toromi Toromi.TorusSeries Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section

/-- Recover the velocity component at the free surface from the two moments. -/
theorem surface_eq (a b : ℝ) :
    surfaceVelocity π (√2) (Column.moments a b).1 (Column.moments a b).2 =
      (velocity (Column.profile a b).val 2 ![0, 0, 0]).re := by
  rw [Column.read_profile, Column.moments_eq]
  simp [angle, Fin.sum_univ_three, surfaceVelocity, tilt]
  have root : (√2)^2 = 2 := sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [root]
  ring

/-- At a known mean, a signed surface velocity already detects the
contrast. A surface speed alone can lose the direction. -/
theorem surface_detects (m s r : ℝ) :
    surfaceVelocity π (√2) m s = surfaceVelocity π (√2) m r ↔ s = r := by
  have k : π / 2 ≠ 0 := by positivity
  have l : √2 ≠ 0 := by positivity
  simp only [surfaceVelocity, mul_right_inj' k, add_right_inj, mul_right_inj' l]

/-- At every height and later time in the isolated column, the velocity is
a linear combination of the initial moments. The coefficients are common
to both horizontal components, independent of the initial current. -/
theorem sample_linear (z : Point) (t : ℝ) (ht : 0 ≤ t) :
    ∃ A B : ℝ, ∀ a b : ℝ,
      (velocity (PeriodicIVP.flow.value (Column.profile a b) t).val 2 z).re =
        A * (Column.moments a b).1 + B * (Column.moments a b).2 := by
  let l := exp (-t) * cos (angle Nine.xMode.k z)
  let r := exp (-9*t) * cos (angle Column.third.k z)
  let v := √2 / 4 * (l + 3*r)
  refine ⟨π/2 * (l - (√2 - 1)*v), π/2 * v, fun a b => ?_⟩
  rw [(Column.coast a b t ht).2, Column.read_profile, Column.moments_eq]
  have root : (√2)^2 = 2 := sq_sqrt (by norm_num)
  dsimp [v, l, r]
  field_simp
  ring_nf
  rw [root]
  ring

/-- Reflect the contrast in the mean direction. This fixes the mean and the
speed of every linear combination of the mean and the contrast. -/
theorem reflected_speed (x y p q c a b : ℝ)
    (axis : c * (x^2 + y^2) = 2 * (x*p + y*q)) :
    (a*x + b*(c*x - p))^2 + (a*y + b*(c*y - q))^2 =
      (a*x + b*p)^2 + (a*y + b*q)^2 := by
  linear_combination (2*a*b + b^2*c) * axis

def step (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := slow exp t
  let b := fast exp t
  let c := middle a b
  let d := crossWeight (√2) a b
  (meanStep c d p.1 p.2, shearStep c d p.1 p.2)

/-- The matrix acts on the actual half-column averages of the two-mode coast.
The scalar coordinate is angle measured downwards from the free surface. -/
theorem column (a b t : ℝ) (ht : 0 ≤ t) :
    t ∈ (flowPrefix (Column.profile a b)).attained ∧
    PeriodicIVP.flow.value (Column.profile a b) t =
      Column.profile (a * slow exp t) (b * fast exp t) ∧
    step t (Column.moments a b) = Column.moments (a * slow exp t) (b * fast exp t) := by
  obtain ⟨live, value⟩ := Column.coast a b t ht
  refine ⟨live, value, ?_⟩
  rw [Column.moments_eq, Column.moments_eq]
  have e : (√2)^2 = 2 := sq_sqrt (by norm_num)
  apply Prod.ext <;> simp only [step, middle, crossWeight, meanStep, shearStep] <;>
    ring_nf <;> rw [e] <;> ring

/-- Recover the two cosine amplitudes from the velocity moments. -/
def reconstruct [Add R] [Sub R] [Mul R] [Div R] [OfNat R 1] [OfNat R 2] [OfNat R 3]
    [OfNat R 4] (pi rootTwo m s : R) : R × R :=
  let y := rootTwo / 4 * (s - tilt rootTwo * m)
  (pi/2 * (m+y), 3*pi/2 * y)

def amplitudes (m s : ℝ) := reconstruct π (√2) m s

/-- At one point the bead samples a weighted average of the two layers.
Here m and s have already been divided by the depth. -/
theorem contact_layers (m s : ℝ) :
    contactBlend (tilt (√2)) m s =
      (√2 / 2) * (m + s) + (1 - √2 / 2) * (m - s) := by
  unfold contactBlend tilt
  ring

/-- In the two-cosine fit this same reading determines the slow
contribution to the surface velocity, even if the surface runs back. -/
theorem slow_from_contact (m s : ℝ) :
    (amplitudes m s).1 = π * (2 + √2) / 8 * contactBlend (tilt (√2)) m s := by
  simp only [amplitudes, reconstruct, contactBlend, tilt]
  ring_nf
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem read_amplitudes (m s : ℝ) :
    Column.moments (amplitudes m s).1 (amplitudes m s).2 = (m,s) := by
  let y := √2 / 4 * (s - (√2 - 1) * m)
  change Column.moments (π/2 * (m+y)) (3*π/2 * y) = _
  rw [Column.moments_eq]
  have e : (√2)^2 = 2 := sq_sqrt (by norm_num)
  have z : √2 * (√2 + √2) = 4 := by nlinarith
  have r : (√2 - 1) * (m+y) + (√2 + 1) * y = s := by
    calc
      _ = (√2 - 1) * m + (√2 * (√2 + √2))/4 * (s - (√2 - 1)*m) := by unfold y; ring
      _ = s := by rw [z]; ring
  rw [← mul_assoc, ← mul_assoc]
  have a : 2 / π * (π / 2) = 1 := by field_simp
  have b : 2 / (3 * π) * (3 * π / 2) = 1 := by field_simp
  simp only [a, b, one_mul, add_sub_cancel_right]
  exact Prod.ext rfl r

/-- No restriction on the current in either half is needed to use the formula. -/
theorem spans (m s : ℝ) : ∃ a b, Column.moments a b = (m,s) :=
  ⟨_, _, read_amplitudes m s⟩

/-- Read a single component of the isolated column. Here m and s are
velocity moments, after dividing out the depth. -/
def columnVelocity (t : ℝ) (z : Point) (m s : ℝ) :=
  let ab := amplitudes m s
  (velocity (PeriodicIVP.flow.value (Column.profile ab.1 ab.2) t).val 2 z).re

/-- Reversing just one zero-mean component negates that component for
the entire isolated coast. The other component can be kept as it is. -/
theorem opposed_component (s t : ℝ) (ht : 0 ≤ t) (z : Point) :
    columnVelocity t z 0 (-s) = -columnVelocity t z 0 s := by
  obtain ⟨A, B, read⟩ := sample_linear z t ht
  unfold columnVelocity
  dsimp only
  rw [read, read, read_amplitudes, read_amplitudes]
  ring

/-- Reflect the initial contrast across the initial mean. The speed agrees
pointwise throughout the two componentwise coasts. -/
theorem reflected_column (x y p q c : ℝ)
    (axis : c * (x^2 + y^2) = 2 * (x*p + y*q)) (t : ℝ) (ht : 0 ≤ t) (z : Point) :
    columnVelocity t z x (c*x - p) ^ 2 + columnVelocity t z y (c*y - q) ^ 2 =
      columnVelocity t z x p ^ 2 + columnVelocity t z y q ^ 2 := by
  obtain ⟨A, B, read⟩ := sample_linear z t ht
  have sample (m s : ℝ) : columnVelocity t z m s = A*m + B*s := by
    unfold columnVelocity
    dsimp only
    rw [read, read_amplitudes]
  simp only [sample]
  exact reflected_speed x y p q c A B axis

/-- The browser stores momenta. At any positive depth, realize its entire
mixing step by measuring a single attained, unforced Navier–Stokes motion.
Here rate = ν(π/2)². Depth stays fixed for this step only. -/
theorem local_coast (m s h rate dt : ℝ) (hh : 0 < h) (hr : 0 ≤ rate) (hd : 0 ≤ dt) :
    let t := clock rate dt h
    ∃ u, Column.measure u = (m/h, s/h) ∧ t ∈ (flowPrefix u).attained ∧
      let q := Column.measure (PeriodicIVP.flow.value u t)
      step t (m,s) = (h*q.1, h*q.2) := by
  intro t
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hr hd) (mul_self_nonneg h)
  obtain ⟨a,b,initial⟩ := spans (m/h) (s/h)
  obtain ⟨live,value,update⟩ := column a b t ht
  refine ⟨Column.profile a b, initial, live, ?_⟩
  rw [value]
  change step t (m,s) = (h * (Column.moments _ _).1, h * (Column.moments _ _).2)
  rw [← update,initial]
  apply Prod.ext <;> simp only [step, meanStep, shearStep] <;> field_simp

/-- The viscous substep cannot add to the two-layer kinetic energy. -/
theorem dissipates (m s t : ℝ) (ht : 0 ≤ t) :
    (step t (m,s)).1^2 + (step t (m,s)).2^2 ≤ m^2 + s^2 := by
  obtain ⟨a,b,h⟩ := spans m s
  have dec (x u : ℝ) (hu : u ≤ 0) : (x * exp u)^2 ≤ x^2 := by
    rw [mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    exact pow_le_one₀ (exp_pos u).le (exp_le_one_iff.mpr hu)
  let E (p : ℝ × ℝ) := p.1^2 + p.2^2
  have norm (x y : ℝ) : E (Column.moments x y) =
      (1 + (√2-1)^2) * (2 / π * x)^2 + (1 + (√2+1)^2) * (2 / (3 * π) * y)^2 := by
    rw [Column.moments_eq]
    have e : (√2)^2 = 2 := sq_sqrt (by norm_num)
    dsimp [E]; ring_nf; rw [e]; ring
  change E (step t (m,s)) ≤ E (m,s)
  rw [← h, (column a b t ht).2.2, norm, norm, slow, fast, ← mul_assoc (2 / π),
      ← mul_assoc (2 / (3 * π))]
  exact add_le_add (mul_le_mul_of_nonneg_left (dec _ _ (by linarith)) (by positivity))
    (mul_le_mul_of_nonneg_left (dec _ _ (by linarith)) (by positivity))

/-- At the same initial mean and any positive release time, one later
mean distinguishes *all* different initial contrasts in this column. -/
theorem mean_detects (m s r t : ℝ) (ht : 0 < t) :
    (step t (m,s)).1 = (step t (m,r)).1 ↔ s = r := by
  have diff : fast exp t < slow exp t := by
    unfold fast slow
    exact exp_lt_exp.mpr (by linarith)
  have pos : 0 < crossWeight (√2) (slow exp t) (fast exp t) :=
    div_pos (mul_pos (sub_pos.mpr diff) (by positivity)) (by norm_num)
  simp only [step, meanStep, add_right_inj, mul_right_inj' pos.ne']

/-- The first cosine gives the hand its depth profile. -/
theorem stroke (a : ℝ) :
    (Column.moments a 0).2 = tilt (√2) * (Column.moments a 0).1 := by
  simp [Column.moments_eq, tilt]

/-- Twice the advective flux equals the sum from the two halves, including
when the mean momentum vanishes. -/
theorem stress (m s u v : ℝ) :
    2 * flux m s u v = (m+s)*(u+v) + (m-s)*(u-v) := by unfold flux; ring

/-- Work per unit area along the stroke, including the shear already there. -/
theorem work_eq (m s k i h : ℝ) (hh : 0 < h) :
    work i ((m+k*s)/h) (1+k*k) (i/h) =
      ((m+i)^2 + (s+k*i)^2 - (m^2+s^2)) / (2*h) := by
  unfold work
  field_simp
  ring

/-- Repartition two provisional layers of depths (h ± e)/2 with the
velocity of the donating layer. The total m stays fixed. -/
theorem donor (h m s e : ℝ) (hh : 0 < h) :
    exchange abs h m s e =
      s - e * (if 0 ≤ e then (m+s)/(h+e) else (m-s)/(h-e)) := by
  unfold exchange
  split
  · rename_i he
    rw [abs_of_nonneg he]
    have : 0 < h + e := by linarith
    field_simp
    ring
  · rename_i he
    rw [abs_of_neg (lt_of_not_ge he), ← sub_eq_add_neg]
    have : 0 < h - e := by linarith
    field_simp
    ring

end
end Water
