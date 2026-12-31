import Water.Torque

/-! Two smooth preparations on the square [0,2]². Reversing the
horizontal velocity preserves the cell means, first moments, averaged
stresses and normal face velocities. The interior horizontal cut still
carries opposite amounts of horizontal momentum. This is an
instantaneous test at unit depth, before any time evolution. -/

namespace Water.Unseen

/-- Arithmetic for the OCaml release. The client supplies sine and
cosine, just as the water formulas take a scalar implementation. -/
def release {R : Type} [Sub R] [Mul R] [Div R] [OfNat R 1]
    [OfNat R 2] [OfNat R 3] [OfNat R 4]
    (sine cosine : R → R) (p s x y : R) : R × R :=
  let h := cosine (p/2*y)
  (s * (sine (2*p*x) - 2*sine (4*p*x)) * (1 - 3*(h*h)),
    2*cosine (p/2*x)*sine (p/2*y))

open Real
noncomputable section

def u (s x : ℝ) := s*(sin (2*π*x) - 2*sin (4*π*x))
def v (x y : ℝ) := 2*cos (π/2*x)*sin (π/2*y)

/-- This even factor preserves the horizontal face reading at y = 1
and cancels the cross stress in each entire row. -/
def g (y : ℝ) := 1 - 3*cos (π/2*y)^2
def w (s x y : ℝ) := u s x * g y

theorem release_eq (s x y : ℝ) : release sin cos π s x y = (w s x y, v x y) := by
  simp only [release, w, g, u, v, pow_two]

theorem factor (y : ℝ) : g y = -(1 + 3*cos (π*y))/2 := by
  rw [g, show π*y = 2*(π/2*y) by ring, cos_two_mul]
  ring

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

/-- Inside this open rectangle the two preparations move a marker
in opposite horizontal directions at release. -/
theorem signs {x y : ℝ} (hx : x ∈ Set.Ioo (1/4) (1/2)) (hy : y ∈ Set.Ioo (2/3) 1) :
    0 < w 1 x y ∧ w (-1) x y < 0 := by
  have lo := mul_lt_mul_of_pos_left hx.1 pi_pos
  have hi := mul_lt_mul_of_pos_left hx.2 pi_pos
  have first : 0 < sin (2*π*x) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have second : sin (4*π*x) < 0 := by
    rw [show 4*π*x = (4*π*x-π)+π by ring, sin_add_pi, neg_lt_zero]
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have pos : 0 < g y := by
    have cmp : cos (π*y) < cos (π-π/3) := by
      apply cos_lt_cos_of_nonneg_of_le_pi
      · linarith [pi_pos]
      · linarith [mul_lt_mul_of_pos_left hy.2 pi_pos]
      · linarith [mul_lt_mul_of_pos_left hy.1 pi_pos]
    rw [cos_pi_sub, cos_pi_div_three] at cmp
    rw [factor]
    linarith
  exact ⟨mul_pos (by unfold u; linarith) pos, mul_neg_of_neg_of_pos (by unfold u; linarith) pos⟩

/-- A closed disk of radius 1/16 about (3/8,7/8) lies in that rectangle.
Every point of the disk gives the same sign test. -/
theorem disk {x y : ℝ} (h : (x-3/8)^2 + (y-7/8)^2 ≤ (1/16)^2) :
    0 < w 1 x y ∧ w (-1) x y < 0 := by
  have hx := abs_le_of_sq_le_sq' (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h) (by norm_num)
  have hy := abs_le_of_sq_le_sq' (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h) (by norm_num)
  exact signs ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩

open MeasureTheory

/-- The mean horizontal velocity of any unit dose supported on the
disk distinguishes the two preparations at release. -/
theorem dose (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ᵐ z ∂μ, (z.1-3/8)^2 + (z.2-7/8)^2 ≤ (1/16)^2) :
    0 < (∫ z, w 1 z.1 z.2 ∂μ) ∧ (∫ z, w (-1) z.1 z.2 ∂μ) < 0 := by
  let f := fun z : ℝ × ℝ => w 1 z.1 z.2
  have pos : ∀ᵐ z ∂μ, 0 < f z := h.mono fun _ hz => (disk hz).1
  have nonneg : 0 ≤ᵐ[μ] f := pos.mono fun _ hz => hz.le
  have ok : Integrable f μ := by
    apply Integrable.of_bound (smooth 1).1.continuous.aestronglyMeasurable 6
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, w, abs_mul]
    apply le_trans (b := 3 * 2) _ (by norm_num)
    apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
    · unfold u
      rw [one_mul, abs_le]
      constructor <;> linarith [abs_le.mp (abs_sin_le_one (2*π*z.1)),
        abs_le.mp (abs_sin_le_one (4*π*z.1))]
    · rw [factor, abs_le]
      constructor <;> linarith [abs_le.mp (abs_cos_le_one (π*z.2))]
  have p : 0 < ∫ z, f z ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae nonneg)
    intro he
    have zero := (integral_eq_zero_iff_of_nonneg_ae nonneg ok).mp he.symm
    obtain ⟨z, hz, hzero⟩ := (pos.and zero).exists
    exact hz.ne' hzero
  have reverse (z : ℝ × ℝ) : w (-1) z.1 z.2 = -f z := by unfold f w u; ring
  exact ⟨p, by simp only [reverse, integral_neg, neg_lt_zero]; exact p⟩

end
end Water.Unseen
