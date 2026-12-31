import Water.Torque

/-! Two smooth preparations on the square [0,2]². The signed horizontal
velocity is invisible to cell means, first moments, averaged stresses and
the normal face velocities. The interior horizontal cut still carries
opposite amounts of horizontal momentum. This is an instantaneous
test at unit depth, before specifying any time evolution. -/

namespace Water.Unseen
open Real
noncomputable section

def u (s x : ℝ) := s*(sin (2*π*x) - 2*sin (4*π*x))
def v (x y : ℝ) := 2*cos (π/2*x)*sin (π/2*y)

/-- This even factor preserves the horizontal face reading at y = 1
and cancels the cross stress in each entire row. -/
def g (y : ℝ) := 1 - 3*cos (π/2*y)^2
def w (s x y : ℝ) := u s x * g y

theorem face_value (s x : ℝ) : w s x 1 = u s x := by
  simp [w, g]

theorem smooth (s : ℝ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => w s z.1 z.2) ∧
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => v z.1 z.2) := by
  unfold w g u v
  constructor <;> fun_prop

theorem flat : HasDerivAt g 0 0 ∧ HasDerivAt g 0 2 := by
  have d (y : ℝ) : HasDerivAt g (3*π*cos (π/2*y)*sin (π/2*y)) y := by
    have h := ((hasDerivAt_id' y).const_mul (π/2)).cos
    apply (((h.pow 2).const_mul 3).const_sub 1).congr_deriv
    ring
  exact ⟨by simpa using d 0, by simpa using d 2⟩

/-- All vertical faces and all cell centres lie on these lines. -/
theorem sample (s y : ℝ) (i : ℕ) : w s (i/2) y = 0 := by
  rw [w, u, show 2*π*(i/2) = i*π by ring,
    show 4*π*(i/2) = ((2*i : ℕ) : ℝ)*π by push_cast; ring]
  simp only [sin_nat_mul_pi, mul_zero, sub_self, zero_mul]

theorem walls (x : ℝ) : v x 0 = 0 ∧ v x 2 = 0 := by
  simp [v]

theorem energy (s x y : ℝ) :
    w (-s) x y ^ 2 + v x y ^ 2 = w s x y ^ 2 + v x y ^ 2 := by
  unfold w u
  ring

private def first (x : ℝ) := (cos (4*π*x) - cos (2*π*x))/(2*π)
private def second (x : ℝ) :=
  (sin (4*π*x)/(4*π) - sin (2*π*x)/(2*π))/(2*π)

private theorem vanish (i : ℕ) : first i = 0 ∧ second i = 0 := by
  have four : 4*π*i = ((2*i : ℕ) : ℝ)*(2*π) := by push_cast; ring
  have sine (k : ℕ) : sin (k*(2*π)) = 0 := by
    rw [show k*(2*π) = ((2*k : ℕ) : ℝ)*π by push_cast; ring, sin_nat_mul_pi]
  simp only [first, second, four, mul_comm (2*π) (i : ℝ), cos_nat_mul_two_pi,
    sine, sub_self, zero_div, and_self]

private theorem dFirst (x : ℝ) : HasDerivAt first (u 1 x) x := by
  have d (k : ℝ) := ((hasDerivAt_id' x).const_mul k).cos
  apply (((d (4*π)).sub (d (2*π))).div_const (2*π)).congr_deriv
  unfold u
  field_simp
  ring

private theorem dSecond (x : ℝ) : HasDerivAt second (first x) x := by
  have d (k : ℝ) := (((hasDerivAt_id' x).const_mul k).sin.div_const k)
  apply (((d (4*π)).sub (d (2*π))).div_const (2*π)).congr_deriv
  unfold first
  field_simp

/-- Testing against any affine function covers both coordinates of
the first moment, with an arbitrary choice of origin. -/
theorem moments (s a b c : ℝ) (i j : ℕ) :
    ∫ y in (j : ℝ)..j+1, ∫ x in (i : ℝ)..i+1, (a+b*y+c*x)*w s x y = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro y _
  dsimp only
  let F := fun x => s*g y*((a+b*y+c*x)*first x - c*second x)
  have d (x : ℝ) : HasDerivAt F ((a+b*y+c*x)*w s x y) x := by
    have t := ((hasDerivAt_id' x).const_mul c).const_add (a+b*y)
    apply (((t.mul (dFirst x)).sub ((dSecond x).const_mul c)).const_mul (s*g y)).congr_deriv
    unfold w u
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by unfold w u; fun_prop) _ _)]
  have endPt := vanish (i+1)
  push_cast at endPt
  simp [F, (vanish i).1, (vanish i).2, endPt.1, endPt.2]

theorem row (j : ℕ) (hj : j < 2) :
    (∫ y in (j:ℝ)..j+1, g y * sin (π/2*y)) = 0 := by
  let F := fun y => 2/π * (cos (π/2*y)^3 - cos (π/2*y))
  have d (y : ℝ) : HasDerivAt F (g y * sin (π/2*y)) y := by
    have h := ((hasDerivAt_id' y).const_mul (π/2)).cos
    apply (((h.pow 3).sub h).const_mul (2/π)).congr_deriv
    unfold g
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
    (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)]
  interval_cases j <;> norm_num [F]

theorem cross_zero (s : ℝ) (i j : ℕ) (hj : j < 2) :
    (∫ y in (j:ℝ)..j+1, ∫ x in (i:ℝ)..i+1, w s x y * v x y) = 0 := by
  have sep (x y : ℝ) :
      w s x y * v x y = u s x * (2*cos (π/2*x)) * (g y * sin (π/2*y)) := by
    unfold w v
    ring
  simp only [sep, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    row j hj, mul_zero]

/-- The three independent entries of the symmetric unit-depth
momentum flux tensor, averaged on one unit cell. -/
def stress (s : ℝ) (i j : ℕ) :=
  let mean := fun f : ℝ → ℝ → ℝ => ∫ y in (j:ℝ)..j+1, ∫ x in (i:ℝ)..i+1, f x y
  (mean (fun x y => w s x y ^ 2), mean (fun x y => w s x y * v x y), mean (fun x y => v x y ^ 2))

theorem stress_eq (s : ℝ) (i j : ℕ) (hj : j < 2) :
    stress (-s) i j = stress s i j := by
  have square (x y : ℝ) : w (-s) x y ^ 2 = w s x y ^ 2 :=
    add_right_cancel (energy s x y)
  simp only [stress, square, cross_zero _ i j hj]

private def rate (k : ℕ) := (k+1/2)*π
private def wave (k : ℕ) (x : ℝ) := sin (rate k * x)

private theorem integrate (k : ℕ) : (∫ x in (0:ℝ)..2, wave k x) = 2 / rate k := by
  have pos : 0 < rate k := by unfold rate; positivity
  have d (x : ℝ) :
      HasDerivAt (fun t => -cos (rate k * t)/rate k) (wave k x) x := by
    apply ((((hasDerivAt_id' x).const_mul (rate k)).cos.neg).div_const (rate k)).congr_deriv
    unfold wave
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _)]
  rw [show rate k * 2 = k*(2*π)+π by unfold rate; ring, cos_nat_mul_two_pi_add_pi,
    mul_zero, cos_zero]
  ring

private theorem product (s x : ℝ) :
    w s x 1 * v x 1 = s*((wave 1 x + wave 2 x) - 2*(wave 3 x + wave 4 x)) := by
  rw [face_value]
  unfold u v wave
  rw [mul_one, sin_pi_div_two,
    show rate 1 * x = 2*π*x - π/2*x by norm_num [rate]; ring,
    show rate 2 * x = 2*π*x + π/2*x by norm_num [rate]; ring,
    show rate 3 * x = 4*π*x - π/2*x by norm_num [rate]; ring,
    show rate 4 * x = 4*π*x + π/2*x by norm_num [rate]; ring]
  simp only [sin_sub, sin_add]
  ring

/-- The integrated product on y = 1. The same normal field v crosses
this face in both preparations. -/
theorem carried (s : ℝ) :
    (∫ x in (0:ℝ)..2, w s x 1 * v x 1) = s * (32 / (315*π)) := by
  have ok (k : ℕ) : IntervalIntegrable (wave k) MeasureTheory.volume 0 2 :=
    Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _
  simp only [product]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((ok 1).add (ok 2)) (((ok 3).add (ok 4)).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ok 1) (ok 2),
    intervalIntegral.integral_add (ok 3) (ok 4), integrate, integrate, integrate, integrate]
  congr 1
  norm_num [rate]
  field_simp
  ring

/-- Exact transverse momentum fluxes, integrated over unit edges. -/
def xFace (s : ℝ) (i j : ℕ) :=
  ∫ y in (j:ℝ)..j+1, w s i y * v i y

def yFace (s : ℝ) (i j : ℕ) :=
  ∫ x in (i:ℝ)..i+1, w s x j * v x j

/-- The full product has one value at any point. Its integrals over
the two perpendicular cuts differ. This is the moment of the resolved
cell transfers, with each cell represented at its centre. -/
theorem resolved (s x y : ℝ) :
    Torque.moment 1 1 x y (xFace s) (yFace s) = -(s * (32 / (315*π))) := by
  have zero (i : ℕ) (t : ℝ) : w s i t = 0 := by simpa using sample s t (2*i)
  have hx (i j : ℕ) : xFace s i j = 0 := by simp [xFace, zero]
  have hy (i : ℕ) : yFace s i 0 = 0 ∧ yFace s i (1+1) = 0 := by
    norm_num [yFace, v]
  rw [Torque.faces 1 1 x y _ _ (fun j => ⟨hx _ j, hx _ j⟩) hy]
  norm_num [hx, Finset.sum_range_succ, yFace]
  have ok (a b : ℝ) : IntervalIntegrable (fun t => w s t 1 * v t 1) MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (by unfold w u v; fun_prop) _ _
  rw [← neg_add_rev, intervalIntegral.integral_add_adjacent_intervals (ok 0 1) (ok 1 2), carried]

/-- Equal cell stress tensors do not determine this angular reading. -/
theorem obstruction (x y : ℝ) :
    (∀ i j, j < 2 → stress (-1) i j = stress 1 i j) ∧
    Torque.moment 1 1 x y (xFace (-1)) (yFace (-1)) ≠
      Torque.moment 1 1 x y (xFace 1) (yFace 1) := by
  refine ⟨stress_eq 1, ?_⟩
  rw [resolved, resolved]
  have : 0 < 32 / (315*π) := by positivity
  linarith

end
end Water.Unseen
