import Water

/-! What a signed component at the surface can say about a Freeboard column.
The choice of vertical modes matters even when the two layer means are exact. -/

namespace Water.Surface
open APulso Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Lifetime Real
noncomputable section

private theorem root : 1 < √2 := by
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg (2:ℝ)]

/-- A rounded surface component and a rounded depth mean. Compare with
the surface at zero contrast, allowing for both intervals of uncertainty. -/
theorem sign {m s M V μ ν : ℝ}
    (mean : |m - M| ≤ μ) (top : |surfaceVelocity π (√2) m s - V| ≤ ν) :
    (surfaceVelocity π (√2) (M + μ) 0 < V - ν → 0 < s) ∧
    (V + ν < surfaceVelocity π (√2) (M - μ) 0 → s < 0) := by
  have scale : 0 < π / 2 * (√2 - 1) := mul_pos (by positivity) (sub_pos.mpr root)
  have gain : 0 < π / 2 * √2 := by positivity
  rw [abs_le] at mean top
  unfold surfaceVelocity tilt at top ⊢
  constructor
  · intro h
    apply pos_of_mul_pos_right _ gain.le
    linarith [mul_le_mul_of_nonneg_left mean.2 scale.le]
  · intro h
    apply neg_of_mul_neg_right _ gain.le
    linarith [mul_le_mul_of_nonneg_left mean.1 scale.le]

/-- A material endpoint pays for position errors only at the two dates.
Apply `sign` to this identity to test the time integral of contrast
sampled along the path. The durations may vary. -/
theorem along (n : ℕ) (y dt m s : ℕ → ℝ)
    (follow : ∀ i < n, y (i+1) - y i =
      dt i * surfaceVelocity π (√2) (m i) (s i)) :
    y n - y 0 = surfaceVelocity π (√2)
      (∑ i ∈ Finset.range n, dt i * m i) (∑ i ∈ Finset.range n, dt i * s i) := by
  rw [← Finset.sum_range_sub y n]
  unfold surfaceVelocity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [follow i (Finset.mem_range.mp hi), surfaceVelocity]
  ring

/-- Orient the component with the bulk motion. Both halves can go forward
on average while the very top goes back. -/
theorem return_iff (m s : ℝ) :
    (0 < m + s ∧ 0 < m - s ∧ surfaceVelocity π (√2) m s < 0) ↔
      0 < m + s ∧ √2 * (m + s) < m := by
  have scale (x : ℝ) : π / 2 * x < 0 ↔ x < 0 := by
    simpa using mul_lt_mul_iff_right₀ (b := x) (c := 0) (by positivity : 0 < π / 2)
  rw [surfaceVelocity, tilt, scale]
  constructor
  · rintro ⟨h, _, v⟩
    exact ⟨h, by linarith⟩
  · rintro ⟨h, v⟩
    exact ⟨h, by nlinarith [mul_lt_mul_of_pos_right root h], by linarith⟩

/-- Start two isolated columns with opposite profiles. Read the sum
of their signed surface velocities after two different local times. -/
def opposed (a b t s : ℝ) :=
  let read (p : ℝ × ℝ) := surfaceVelocity π (√2) p.1 p.2
  read (step t (Column.moments a b)) + read (step s (Column.moments (-a) (-b)))

theorem opposed_eq (a b : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    opposed a b t s =
      a * (slow exp t - slow exp s) + b * (fast exp t - fast exp s) := by
  unfold opposed
  rw [(column a b t ht).2.2, (column (-a) (-b) s hs).2.2]
  dsimp only
  rw [surface_eq, surface_eq, Column.read_profile, Column.read_profile]
  simp [angle, Fin.sum_univ_three]
  ring

theorem opposed_equal (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    opposed a b t t = 0 := by simp [opposed_eq a b ht ht]

private theorem twice (a b : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    opposed a b (2*t) (2*s) =
      a * (slow exp t - slow exp s) * (slow exp t + slow exp s) +
      b * (fast exp t - fast exp s) * (fast exp t + fast exp s) := by
  have dbl (r : ℝ) : exp (2*r) = exp r ^ 2 := by rw [two_mul,exp_add,sq]
  rw [opposed_eq a b (by positivity) (by positivity)]
  unfold slow fast
  rw [show -(2*t) = 2*(-t) by ring,show -(2*s) = 2*(-s) by ring,
    show -9*(2*t) = 2*(-9*t) by ring,show -9*(2*s) = 2*(-9*s) by ring,
    dbl,dbl,dbl,dbl]
  ring

/-- The same positive wait and its double identify the two initial
amplitudes whenever one mixing clock runs faster. Both observations
start with the same pair of columns and hold the depths fixed. -/
theorem opposed_identifies {a b c d t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hne : t ≠ s)
    (first : opposed a b t s = opposed c d t s)
    (second : opposed a b (2*t) (2*s) = opposed c d (2*t) (2*s)) :
    a = c ∧ b = d := by
  rw [opposed_eq a b ht.le hs.le,opposed_eq c d ht.le hs.le] at first
  rw [twice a b ht.le hs.le,twice c d ht.le hs.le] at second
  have slow_diff : slow exp t - slow exp s ≠ 0 :=
    sub_ne_zero.mpr (exp_injective.ne (fun h => hne (by linarith)))
  have fast_diff : fast exp t - fast exp s ≠ 0 :=
    sub_ne_zero.mpr (exp_injective.ne (fun h => hne (by linarith)))
  have gap : 0 < (slow exp t + slow exp s) - (fast exp t + fast exp s) :=
    sub_pos.mpr (add_lt_add (exp_lt_exp.mpr (by linarith)) (exp_lt_exp.mpr (by linarith)))
  have ac : a = c := by
    apply mul_right_cancel₀ (mul_ne_zero slow_diff gap.ne')
    linear_combination second - (fast exp t + fast exp s) * first
  rw [ac] at first
  exact ⟨ac, mul_right_cancel₀ fast_diff (add_left_cancel first)⟩

def fifth : Wave.Mode where
  k := (5,0,0)
  nz := by decide
  v := Nine.xMode.v
  real := Nine.xMode.real
  div := by simp [Nine.xMode, freq, PiLp.inner_apply, Fin.sum_univ_three]

def adjusted (a b q : ℝ) : State :=
  addKick (Column.profile a (b + 3*q)) (Wave.cosine fifth (5*q))

theorem read (a b q x : ℝ) :
    (velocity (adjusted a b q).val 2 ![x,0,0]).re =
      (velocity (Column.profile a b).val 2 ![x,0,0]).re +
        (3*q*cos (3*x) + 5*q*cos (5*x)) := by
  rw [adjusted, Thread.read_sum, Complex.add_re, Column.read_profile,
    Column.read_profile, Thread.read_cosine]
  simp [angle, Nine.xMode, Column.third, fifth, vector, Fin.sum_univ_three]
  ring

/-- The perturbation is the derivative of q(sin(3x) + sin(5x)), which
vanishes at both ends and at the boundary between the two layers. -/
theorem unchanged (a b q : ℝ) :
    Column.measure (adjusted a b q) = Column.moments a b := by
  let F := fun x : ℝ => q * (sin (3*x) + sin (5*x))
  have avg (l r : ℝ) (hl : F l = 0) (hr : F r = 0) :
      (∫ x in l..r, (velocity (adjusted a b q).val 2 ![x,0,0]).re) =
      (∫ x in l..r, (velocity (Column.profile a b).val 2 ![x,0,0]).re) := by
    have diff (x : ℝ) : HasDerivAt F (3*q*cos (3*x) + 5*q*cos (5*x)) x := by
      convert ((((hasDerivAt_id' x).const_mul 3).sin.add
        ((hasDerivAt_id' x).const_mul 5).sin).const_mul q) using 1
      all_goals first | rfl | ring
    simp_rw [read]
    have hc : Continuous (fun x : ℝ => (velocity (Column.profile a b).val 2 ![x,0,0]).re) := by
      simp_rw [Column.read_profile]
      simp [angle, Nine.xMode, Column.third, vector, Fin.sum_univ_three]
      fun_prop
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => diff x)
          (Continuous.intervalIntegrable (by fun_prop) _ _), hl, hr, sub_zero, add_zero]
  have mid : F (π/4) = 0 := by
    simp [F, show 3*(π/4) = π - π/4 by ring, show 5*(π/4) = π/4 + π by ring, sin_pi_sub]
  have bed : F (π/2) = 0 := by
    simp [F, show 3*(π/2) = π/2 + π by ring, show 5*(π/2) = π/2 + 2*π by ring]
  dsimp only [Column.moments, Column.measure]
  rw [avg 0 _ (by simp [F]) mid, avg _ _ mid bed]

/-- Admit the fifth mode and the same two averages are compatible with
any prescribed surface component, already among periodic shear states. -/
theorem prescribe (a b v : ℝ) :
    ∃ q : ℝ, Column.measure (adjusted a b q) = Column.moments a b ∧
      (velocity (adjusted a b q).val 2 ![0,0,0]).re = v := by
  refine ⟨(v - (velocity (Column.profile a b).val 2 ![0,0,0]).re) / 8, unchanged _ _ _, ?_⟩
  rw [read]
  simp only [mul_zero, cos_zero]
  ring

/-- Integral of the squared velocity component down to the bed. -/
def square (u : State) : ℝ :=
  ∫ x in (0:ℝ)..π/2, (velocity u.val 2 ![x,0,0]).re ^ 2

theorem integral_even (n : ℕ) (hn : 0 < n) (a r : ℝ) :
    (∫ x in (0:ℝ)..r, a * cos (2*n*x)) = a / (2*n) * sin (2*n*r) := by
  have diff (x : ℝ) :
      HasDerivAt (fun y : ℝ => a / (2*n) * sin (2*n*y)) (a * cos (2*n*x)) x := by
    convert (((hasDerivAt_id' x).const_mul (2*(n:ℝ))).sin.const_mul (a / (2*n))) using 1
    all_goals first | rfl | field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => diff x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem even_wave (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (∫ x in (0:ℝ)..π/2, a * cos (2*n*x)) = 0 := by
  rw [integral_even n hn, show 2*(n:ℝ)*(π/2) = n*π by ring, sin_nat_mul_pi, mul_zero]

/-- The change in integrated square when the two half-column averages
are held fixed. The even nonconstant cosines disappear on integration. -/
theorem square_change (a b q : ℝ) :
    square (adjusted a b q) - square (Column.profile a b) = π/2 * (3*b*q + 17*q^2) := by
  have prod (x y : ℝ) : cos x * cos y = (cos (x-y) + cos (x+y))/2 := by
    linarith [two_mul_cos_mul_cos x y]
  have diff (x : ℝ) :
      (velocity (adjusted a b q).val 2 ![x,0,0]).re ^ 2 -
      (velocity (Column.profile a b).val 2 ![x,0,0]).re ^ 2 =
      3*b*q + 17*q^2 + (3*a*q + 5*q*(b+3*q)) * cos (2*1*x) + (8*a*q) * cos (2*2*x) +
      (5*a*q + 3*b*q + 9*q^2/2) * cos (2*3*x) + (5*q*(b+3*q)) * cos (2*4*x) +
      (25*q^2/2) * cos (2*5*x) := by
    rw [read, Column.read_profile]
    simp [angle, Nine.xMode, Column.third, vector, Fin.sum_univ_three]
    have h₁ := prod (3*x) x
    have h₂ := prod (5*x) x
    have h₃ := prod (5*x) (3*x)
    have h₄ := prod (3*x) (3*x)
    have h₅ := prod (5*x) (5*x)
    ring_nf at h₁ h₂ h₃ h₄ h₅ ⊢
    simp only [cos_zero] at h₄ h₅
    linear_combination 6*a*q*h₁ + 10*a*q*h₂ + 10*q*(b+3*q)*h₃ + (6*b*q+9*q^2)*h₄ + 25*q^2*h₅
  have cont (t : ℝ) : Continuous (fun x : ℝ =>
      (velocity (adjusted a b t).val 2 ![x,0,0]).re ^ 2) := by
    simp_rw [read, Column.read_profile]
    simp [angle, Nine.xMode, Column.third, vector, Fin.sum_univ_three]
    fun_prop
  have base : Continuous (fun x : ℝ =>
      (velocity (Column.profile a b).val 2 ![x,0,0]).re ^ 2) := by
    simp_rw [Column.read_profile]
    simp [angle, Nine.xMode, Column.third, vector, Fin.sum_univ_three]
    fun_prop
  rw [square, square, ← intervalIntegral.integral_sub
    ((cont _).intervalIntegrable _ _) (base.intervalIntegrable _ _)]
  simp_rw [diff]
  repeat rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have z₁ := even_wave 1 (by decide)
  have z₂ := even_wave 2 (by decide)
  have z₃ := even_wave 3 (by decide)
  have z₄ := even_wave 4 (by decide)
  have z₅ := even_wave 5 (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at z₁ z₂ z₃ z₄ z₅
  simp only [z₁, z₂, z₃, z₄, z₅, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Change (a, -17b, 0) to (a, -8b, 15b) without changing the total square. -/
theorem equal_square (a b : ℝ) :
    square (adjusted a (-17*b) (3*b)) = square (Column.profile a (-17*b)) := by
  rw [← sub_eq_zero, square_change]
  ring

/-- Same half-column averages (both forward), same integral of squared
speed, opposite directions of travel at the surface. -/
theorem example_pair :
    let u := Column.profile 12 (-17)
    let w := adjusted 12 (-17) 3
    let p := Column.measure u
    Column.measure w = p ∧ 0 < p.1 + p.2 ∧ 0 < p.1 - p.2 ∧ square w = square u ∧
      (velocity u.val 2 ![0,0,0]).re = -5 ∧ (velocity w.val 2 ![0,0,0]).re = 19 := by
  have top : (velocity (Column.profile 12 (-17)).val 2 ![0,0,0]).re = -5 := by
    rw [Column.read_profile]
    simp [angle, Fin.sum_univ_three]
    norm_num
  have high : √2 < 2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  refine ⟨unchanged _ _ _, ?_, ?_, by simpa using equal_square 12 1, top, ?_⟩
  · change 0 < (Column.moments 12 (-17)).1 + (Column.moments 12 (-17)).2
    rw [Column.moments_eq]
    dsimp
    field_simp
    linarith [root]
  · change 0 < (Column.moments 12 (-17)).1 - (Column.moments 12 (-17)).2
    rw [Column.moments_eq]
    dsimp
    field_simp
    linarith
  · rw [read, top]
    norm_num

end
end Water.Surface
