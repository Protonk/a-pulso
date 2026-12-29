import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-! Projected sums between endpoints of two diameters on a common
circle. The two entries of a velocity are its complex coordinates in
the meridional and tangential frame of its key. -/

namespace APulso.QuietCircle
noncomputable section

abbrev Coordinates := ℂ × ℂ

def det (x y : Coordinates) : ℂ := x.1 * y.2 - x.2 * y.1

def turn (a b : ℂ) (x : Coordinates) : Coordinates :=
  (a*x.1 + b*x.2, -b*x.1 + a*x.2)

/-- After removing the common factor R²/L from the contraction with
the cross product, the remaining scalar tests proportionality to the
transported coordinates. Here H is the height, R the circle radius
and L the length of a key. -/
theorem contraction (H R L c t : ℂ) (x y : Coordinates)
    (sphere : L^2 = H^2 + R^2) (circle : c^2 + t^2 = 1) :
    (H*(c-1)*x.1 + L*t*x.2) * (-L*t*y.1 - H*(c-1)*y.2) +
    (H*(c-1)*y.1 - L*t*y.2) * (-L*t*x.1 + H*(c-1)*x.2) =
      (1-c) * det (turn (R^2 + (L^2 + H^2)*c) (2*H*L*t) x) y := by
  simp only [det, turn]
  linear_combination (1-c)*(x.1*y.2-x.2*y.1) * sphere +
    L^2*(x.1*y.2-x.2*y.1) * circle

/-- Across a diameter the matrix is scalar. Activity is equivalent
to linear independence of the two coordinate columns. -/
theorem diameter {H R L : ℂ} (height : H ≠ 0)
    (sphere : L^2 = H^2 + R^2) (x w : Coordinates) :
    det (turn (R^2 - (L^2 + H^2)) 0 x) w ≠ 0 ↔ det x w ≠ 0 := by
  have eq : det (turn (R^2 - (L^2 + H^2)) 0 x) w = (-2*H^2) * det x w := by
    simp only [det, turn, sphere]
    ring
  rw [eq]
  exact ⟨fun h z => h (by rw [z, mul_zero]),
    fun h => mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ height)) h⟩

private theorem through {x y z : Coordinates} {a b : ℂ} (hy : y ≠ 0)
    (h : det x y = 0) (g : det (turn a b y) z = 0) :
    det (turn a b x) z = 0 := by
  simp only [det, turn] at h g ⊢
  by_cases h₁ : y.1 = 0
  · have h₂ : y.2 ≠ 0 := fun e => hy (Prod.ext h₁ e)
    apply (mul_eq_zero.mp (show y.2 * _ = 0 from ?_)).resolve_left h₂
    linear_combination x.2 * g + (a*z.2 + b*z.1) * h
  · apply (mul_eq_zero.mp (show y.1 * _ = 0 from ?_)).resolve_left h₁
    linear_combination x.1 * g - (b*z.2 - a*z.1) * h

private theorem along {x y z : Coordinates} (hy : y ≠ 0)
    (h : det x y = 0) (g : det y z = 0) : det x z = 0 := by
  have id (v : Coordinates) : turn 1 0 v = v := by simp [turn]
  simpa only [id] using through (a := 1) (b := 0) hy h (by rwa [id])

/-- Opposite crossings use the same matrix. When they are silent,
independence across one diameter passes to the other. -/
theorem opposite_active {a b : ℂ} {x y z w : Coordinates}
    (invertible : a^2 + b^2 ≠ 0)
    (active : det x w ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (xy : det (turn a b x) y = 0) (wz : det (turn a b w) z = 0) :
    det y z ≠ 0 := by
  intro quiet
  have zw : det z (turn a b w) = 0 := by
    unfold det at wz ⊢
    linear_combination -wz
  have endpts := along hz (along hy xy quiet) zw
  apply mul_ne_zero invertible active
  simp only [det, turn] at endpts ⊢
  linear_combination endpts

/-- The determinant of the real matrix is a positive square, also
for the two ends of a diameter. -/
theorem turn_invertible {H R L c t : ℝ} (height : H ≠ 0)
    (sphere : L^2 = H^2 + R^2) (circle : c^2 + t^2 = 1) :
    (↑(R^2 + (L^2 + H^2)*c) : ℂ)^2 + (↑(2*H*L*t) : ℂ)^2 ≠ 0 := by
  have low : 0 ≤ 1 + c := by nlinarith only [circle, sq_nonneg t, sq_nonneg (1+c)]
  have pos : 0 < L^2 + H^2 + R^2*c := by
    linarith only [sphere, sq_pos_of_ne_zero height, mul_nonneg (sq_nonneg R) low]
  have eq : (R^2 + (L^2 + H^2)*c)^2 + (2*H*L*t)^2 = (L^2 + H^2 + R^2*c)^2 := by
    linear_combination (c^2-1)*(L^2-H^2+R^2) * sphere + 4*H^2*L^2 * circle
  have ne := ne_of_gt (eq.symm ▸ sq_pos_of_pos pos :
    0 < (R^2 + (L^2 + H^2)*c)^2 + (2*H*L*t)^2)
  exact_mod_cast ne

/-- The two compositions have opposite off-diagonal parts. If both
send the line of x to the distinct line of w, their sum must vanish. -/
theorem two_routes {a b d : ℂ} {x y z w : Coordinates}
    (active : det x w ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (xy : det (turn a b x) y = 0) (yw : det (turn d b y) w = 0)
    (xz : det (turn d (-b) x) z = 0) (zw : det (turn a (-b) z) w = 0) :
    a*d = b^2 := by
  have left := through hy xy yw
  have right := through hz xz zw
  have eq : (a*d - b^2) * det x w = 0 := by
    simp only [det, turn] at left right ⊢
    linear_combination (left + right) / 2
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right active)

/-- The separation forced by two silent routes depends only on the
square of the horizontal inner product c. -/
theorem separation {H R L c t : ℝ} {x y z w : Coordinates}
    (sphere : L^2 = H^2 + R^2) (circle : c^2 + t^2 = 1)
    (active : det x w ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (xy : det (turn (↑(R^2 + (L^2 + H^2)*c)) (↑(2*H*L*t)) x) y = 0)
    (yw : det (turn (↑(R^2 - (L^2 + H^2)*c)) (↑(2*H*L*t)) y) w = 0)
    (xz : det (turn (↑(R^2 - (L^2 + H^2)*c)) (-↑(2*H*L*t)) x) z = 0)
    (zw : det (turn (↑(R^2 + (L^2 + H^2)*c)) (-↑(2*H*L*t)) z) w = 0) :
    R^4 * (1-c^2) = 4*H^2*L^2 := by
  have eq : (R^2 + (L^2 + H^2)*c) * (R^2 - (L^2 + H^2)*c) = (2*H*L*t)^2 := by
    exact_mod_cast two_routes active hy hz xy yw xz zw
  linear_combination eq + (L^2 - H^2 + R^2)*c^2 * sphere + 4*H^2*L^2 * circle

/-- The exceptional separation leaves both signed crosses strictly
shorter than the original diameter. The left sides are |p+r|² and
|q+r|², where p and q are the two ends of that diameter. -/
theorem signed_crosses {H R L c : ℝ} (height : H ≠ 0) (radius : R ≠ 0)
    (sphere : L^2 = H^2 + R^2) (sep : R^4 * (1-c^2) = 4*H^2*L^2) :
    4*H^2 + 2*R^2*(1+c) < 4*R^2 ∧ 4*H^2 + 2*R^2*(1-c) < 4*R^2 := by
  have positive : 2*H^2 < R^2 := by
    have lt : (2*H^2)^2 < (R^2)^2 := by
      have diff : (R^2)^2 - (2*H^2)^2 = (R^2*c)^2 + 4*H^2*R^2 := by
        linear_combination sep + 4*H^2 * sphere
      exact sub_pos.mp (diff.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))
    exact (sq_lt_sq₀ (by positivity) (sq_nonneg R)).mp lt
  have diff : (R^2 - 2*H^2)^2 - (R^2*c)^2 = 8*H^4 := by
    linear_combination sep + 4*H^2 * sphere
  have lt : |R^2*c| < R^2 - 2*H^2 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (sub_pos.mpr positive).le).mp
    rw [sq_abs]
    exact sub_pos.mp (diff.symm ▸ (by positivity : 0 < 8*H^4))
  obtain ⟨lo, hi⟩ := abs_lt.mp lt
  constructor <;> linarith only [lo, hi]

/-- Dot product of the two reflection axes p × r and q × r. -/
theorem axis_dot {H R L c t : ℝ} (sphere : L^2 = H^2 + R^2)
    (circle : c^2 + t^2 = 1) :
    (H^2-R^2)*L^2 - (H^2+R^2*c)*(H^2-R^2*c) = -R^4*t^2 := by
  linear_combination (H^2-R^2)*sphere + R^4*circle

/-- Gram determinant of the two axes, equal to L² times the squared
triple product. It is positive for distinct diameters. -/
theorem axis_gram {H R L c t : ℝ} (sphere : L^2 = H^2 + R^2)
    (circle : c^2 + t^2 = 1) :
    (L^4 - (H^2+R^2*c)^2)*(L^4 - (H^2-R^2*c)^2) -
      ((H^2-R^2)*L^2 - (H^2+R^2*c)*(H^2-R^2*c))^2 = 4*H^2*R^4*L^2*t^2 := by
  rw [show L^4 = (L^2)^2 by ring, sphere]
  linear_combination -4*H^2*R^4*(H^2+R^2)*circle

/-- Reflection about the real axis (a,b), scaled by its squared length. -/
def reflect (a b : ℂ) (x : Coordinates) : Coordinates :=
  ((a^2-b^2)*x.1 + 2*a*b*x.2, 2*a*b*x.1 - (a^2-b^2)*x.2)

/-- Two reflections taking x to one common line force x to be
circular when the axes are neither parallel nor perpendicular. -/
theorem two_reflections {a b c d : ℂ} {x y : Coordinates}
    (dot : a*c+b*d ≠ 0) (area : a*d-b*c ≠ 0) (hy : y ≠ 0)
    (first : det (reflect a b x) y = 0)
    (second : det (reflect c d x) y = 0) :
    x.1^2 + x.2^2 = 0 := by
  have rev : det y (reflect c d x) = 0 := by
    unfold det at second ⊢
    linear_combination -second
  have h := along hy first rev
  apply (mul_eq_zero.mp (show (2*(a*c+b*d)*(a*d-b*c)) * _ = 0 from ?_)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) dot) area)
  simp only [det, reflect] at h
  linear_combination h

/-- Every invertible turn preserves either circular line. -/
theorem circular_line {a b : ℂ} {x y : Coordinates}
    (inv : a^2+b^2 ≠ 0) (hx : x ≠ 0) (circ : x.1^2+x.2^2 = 0)
    (quiet : det (turn a b x) y = 0) : det x y = 0 := by
  have nz : turn a b x ≠ 0 := by
    intro z
    have h₁ : a*x.1 + b*x.2 = 0 := congrArg Prod.fst z
    have h₂ : -b*x.1 + a*x.2 = 0 := congrArg Prod.snd z
    apply hx
    apply Prod.ext
    · apply (mul_eq_zero.mp (show (a^2+b^2) * x.1 = 0 from ?_)).resolve_left inv
      linear_combination a*h₁ - b*h₂
    · apply (mul_eq_zero.mp (show (a^2+b^2) * x.2 = 0 from ?_)).resolve_left inv
      linear_combination b*h₁ + a*h₂
  refine along nz ?_ quiet
  simp only [det, turn]
  linear_combination -b*circ

/-- A circular line at the intermediate endpoint forces both ends
of the original diameter onto that same line. -/
theorem circular_diameter {a b d f : ℂ} {x y w : Coordinates}
    (first : a^2+b^2 ≠ 0) (second : d^2+f^2 ≠ 0)
    (hy : y ≠ 0) (circ : y.1^2+y.2^2 = 0)
    (yx : det (turn a b y) x = 0) (yw : det (turn d f y) w = 0) :
    det x w = 0 := by
  have xy := circular_line first hy circ yx
  refine along hy ?_ (circular_line second hy circ yw)
  unfold det at xy ⊢
  linear_combination -xy

/-- Take the first horizontal unit vector as (1,0) and the next two
as (a,t) and (b,u). Their three-by-three Gram determinant vanishes. -/
theorem gram {a b c t u : ℝ} (at₁ : a^2 + t^2 = 1) (bu : b^2 + u^2 = 1)
    (third : c = a*b + t*u) :
    1 + 2*a*b*c - a^2 - b^2 - c^2 = 0 := by
  rw [third]
  linear_combination (b^2 - 1) * at₁ - t^2 * bu

/-- Three distinct lines at one common separation in the plane. -/
theorem three_lines {a b c : ℝ} (distinct : a^2 ≠ 1)
    (ab : a^2 = b^2) (ac : a^2 = c^2)
    (plane : 1 + 2*a*b*c - a^2 - b^2 - c^2 = 0) : 4*a^2 = 1 := by
  have eq : 1 - 3*a^2 = -(2*a*b*c) := by linarith only [ab, ac, plane]
  have fac : (a^2-1)^2 * (4*a^2-1) = 0 := by
    have sq : (1-3*a^2)^2 = 4*a^2*a^2*a^2 := by
      rw [eq, neg_sq, mul_pow, mul_pow, ← ab, ← ac]
      ring
    linear_combination -sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_left
    (pow_ne_zero _ (sub_ne_zero.mpr distinct)))

/-- The square of the ratio of the height to the length is rational
for lattice keys. The exceptional separation would make 7 a rational
square. -/
theorem ratio_obstruction (u : ℚ) : 3*(1-(u:ℝ))^2 ≠ 16*(u:ℝ) := by
  intro eq
  have bad : IsSquare ((7:ℕ):ℚ) := by
    refine ⟨(3*u-11)/4, ?_⟩
    apply Rat.cast_injective (α := ℝ)
    push_cast
    linear_combination -3/16 * eq
  exact (show Nat.Prime 7 by decide).not_isSquare (Rat.isSquare_natCast_iff.mp bad)

/-- Three active diameters cannot all have silent crossings at a
rational squared height ratio. The three equations come from applying
the two-route calculation to each pair of diameters. -/
theorem no_three {H R L a b c : ℝ} {u : ℚ} (hL : L ≠ 0) (hR : R ≠ 0)
    (sphere : L^2 = H^2 + R^2) (ratio : H^2 = (u:ℝ)*L^2)
    (distinct : a^2 ≠ 1) (plane : 1 + 2*a*b*c - a^2 - b^2 - c^2 = 0)
    (first : R^4 * (1-a^2) = 4*H^2*L^2)
    (second : R^4 * (1-b^2) = 4*H^2*L^2)
    (third : R^4 * (1-c^2) = 4*H^2*L^2) : False := by
  have same {d : ℝ} (other : R^4 * (1-d^2) = 4*H^2*L^2) : a^2 = d^2 := by
    have eq := mul_left_cancel₀ (pow_ne_zero _ hR) (first.trans other.symm)
    linarith only [eq]
  have value := three_lines distinct (same second) (same third) plane
  have rad : R^2 = (1-(u:ℝ))*L^2 := by linear_combination -sphere - ratio
  apply ratio_obstruction u
  apply mul_left_cancel₀ (pow_ne_zero 4 hL)
  rw [show R^4 = (R^2)^2 by ring, rad, ratio] at first
  linear_combination 4 * first + ((1-(u:ℝ))*L^2)^2 * value

end
end APulso.QuietCircle
