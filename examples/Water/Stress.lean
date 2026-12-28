import Water.Sweep
import Water.Surface

/-! Normal momentum crossing a face. The player averages the square
of the fitted profile. The control squares two slab averages.
The horizontal coupling is a discrete model in both cases. -/

namespace Water.Stress

section Arithmetic
variable {R : Type} [Add R] [Mul R] [Div R] [OfNat R 2]

def meanSquare (a b : R) := (a*a + b*b)/2

def contrastSquare [Sub R] [OfNat R 3] (pi a b : R) :=
  (a*a + 2*a*b - b*b/3)/pi

def shearFace [Sub R] (speed s S r R' : R) := (r + R' - speed*(S-s))/2
end Arithmetic

open APulso Toromi Toromi.Sobolev Toromi.TorusSeries Real
noncomputable section

def average (f : ℝ → ℝ) (l r : ℝ) := (∫ x in l..r, f x)/(r-l)

/-- Exact cost of replacing the current by one slab average. -/
theorem variance {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ} (hl : l < r) :
    let m := average f l r
    let v := average (fun x => (f x - m)^2) l r
    average (fun x => (f x)^2) l r - m^2 = v ∧ 0 ≤ v := by
  intro m v
  constructor
  · have expand (x : ℝ) : (f x - m)^2 = f x ^ 2 - (2*m)*f x + m^2 := by ring
    dsimp only [v, average]
    simp_rw [expand]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    unfold m average
    field_simp [(sub_pos.mpr hl).ne']
    ring
  exact div_nonneg (intervalIntegral.integral_nonneg hl.le (fun _ _ => sq_nonneg _))
    (sub_nonneg.mpr hl.le)

def current (a b x : ℝ) := (velocity (Column.profile a b).val 2 ![x,0,0]).re

theorem read (a b x : ℝ) : current a b x = a*cos x + b*cos (3*x) := by
  rw [current, Column.read_profile]
  simp [angle, Nine.xMode, Column.third, vector, Fin.sum_univ_three]

theorem continuous (a b : ℝ) : Continuous (current a b) := by
  simp_rw [show current a b = fun x => a*cos x + b*cos (3*x) from funext (read a b)]
  fun_prop

theorem product (x y : ℝ) : cos x * cos y = (cos (x-y) + cos (x+y))/2 := by
  linarith [two_mul_cos_mul_cos x y]

private theorem primitive (a b r : ℝ) :
    (∫ x in (0:ℝ)..r, current a b x ^ 2) =
      r * meanSquare a b + (a*a/2+a*b)/2*sin (2*r) +
      a*b/4*sin (4*r) + (b*b/2)/6*sin (6*r) := by
  have expand (x : ℝ) : current a b x ^ 2 =
      meanSquare a b + (a*a/2+a*b) * cos (2*1*x) +
      a*b * cos (2*2*x) + (b*b/2) * cos (2*3*x) := by
    rw [read,meanSquare]
    have p := product x x
    have q := product (3*x) x
    have w := product (3*x) (3*x)
    ring_nf at p q w ⊢
    simp only [cos_zero] at p w
    linear_combination a^2*p + 2*a*b*q + b^2*w
  simp_rw [expand]
  repeat rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have u := Surface.integral_even 1 (by decide)
  have v := Surface.integral_even 2 (by decide)
  have w := Surface.integral_even 3 (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at u v w
  rw [u,v,w,intervalIntegral.integral_const,smul_eq_mul]
  ring_nf

theorem square (a b : ℝ) :
    Surface.square (Column.profile a b) = π/2 * meanSquare a b := by
  change (∫ x in (0:ℝ)..π/2, current a b x ^ 2) = _
  rw [primitive,show 2*(π/2) = π by ring,show 4*(π/2) = 2*π by ring,
      show 6*(π/2) = ↑(3:ℕ)*π by push_cast; ring, sin_pi,sin_two_pi,sin_nat_mul_pi]
  ring

/-- Average and half-difference of the two half-column mean squares. -/
theorem halves (a b : ℝ) :
    let f := fun x => current a b x ^ 2
    let q := meanSquare a b
    let r := contrastSquare π a b
    average f 0 (π/4) = q+r ∧ average f (π/4) (π/2) = q-r := by
  have top := primitive a b (π/4)
  rw [show 2*(π/4) = π/2 by ring, show 4*(π/4) = π by ring, show 6*(π/4) = π/2+π by ring,
      sin_pi_div_two, sin_pi,sin_add_pi,sin_pi_div_two] at top
  have h : Continuous (fun x => current a b x ^ 2) := (continuous a b).pow 2
  have both : (∫ x in (0:ℝ)..π/2, current a b x ^ 2) = _ := square a b
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 (π/4)) (h.intervalIntegrable (π/4) (π/2)),top] at both
  dsimp only [average, contrastSquare]
  rw [top,show π/2-π/4 = π/4 by ring,sub_zero]
  constructor
  · field_simp; ring
  field_simp
  linarith

/-- For the actual two input velocities m ± s, the additional normal
stress per unit depth is the mean of the two within-slab variances. -/
theorem cost (m s : ℝ) :
    let p := amplitudes m s
    let u := current p.1 p.2
    let loss := meanSquare p.1 p.2 - flux m s m s
    loss = (average (fun x => (u x - (m+s))^2) 0 (π/4) +
      average (fun x => (u x - (m-s))^2) (π/4) (π/2)) / 2 ∧ 0 ≤ loss := by
  intro p u loss
  have h : Column.moments p.1 p.2 = (m,s) := read_amplitudes m s
  have pair : ((average u 0 (π/4) + average u (π/4) (π/2))/2,
      (average u 0 (π/4) - average u (π/4) (π/2))/2) = (m,s) := by
    simp only [average,sub_zero,show π/2-π/4 = π/4 by ring]
    exact h
  rw [Prod.mk.injEq] at pair
  have upper : average u 0 (π/4) = m+s := by linarith
  have lower : average u (π/4) (π/2) = m-s := by linarith
  have c : Continuous u := continuous p.1 p.2
  have x := variance c (by positivity : 0 < π/4)
  have y := variance c (by linarith [pi_pos] : π/4 < π/2)
  dsimp only at x y
  rw [upper] at x
  rw [lower] at y
  have z := halves p.1 p.2
  dsimp only at z
  unfold loss flux
  unfold u at x y ⊢
  constructor <;> linarith [z.1,z.2]

/-- Interchanging the upper and lower averages fixes the uniform-layer
stress. In the fitted column it changes the stress by a mixed term. -/
theorem swap (m s : ℝ) :
    let p := amplitudes m s
    let q := amplitudes m (-s)
    meanSquare p.1 p.2 - meanSquare q.1 q.2 = π^2/8 * (5 - 4*√2) * m*s := by
  simp only [amplitudes,reconstruct,meanSquare,tilt]
  ring_nf
  rw [show (√2:ℝ)^3 = (√2)^2 * √2 by ring, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- The fitted normal stress ignores a swap precisely for equal or
opposite half-column velocities. -/
theorem swap_eq_iff (m s : ℝ) :
    let p := amplitudes m s
    let q := amplitudes m (-s)
    meanSquare p.1 p.2 = meanSquare q.1 q.2 ↔ m = 0 ∨ s = 0 := by
  have coeff : 5 - 4*√2 ≠ (0:ℝ) := by
    intro h
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  dsimp only
  rw [← sub_eq_zero, swap]
  simp [mul_eq_zero, coeff, pi_ne_zero]

/-- Both parts of the correction enter before the conservative update.
The face speed, pressure and momentum jump are held fixed. -/
theorem layers (g speed h H m M s S q Q r R : ℝ) :
    let f := Sweep.normal g speed h H m M q Q
    let e := shearFace speed s S r R
    f+e = Sweep.normal g speed h H (m+s) (M+S) (q+r) (Q+R) ∧
    f-e = Sweep.normal g speed h H (m-s) (M-S) (q-r) (Q-R) := by
  simp only [Sweep.normal,shearFace]
  constructor <;> ring

/-- Refit only the middle column. Keep all depths, momenta, outer
fluxes and both numerical speeds fixed. Changing its depth-integrated
mean square changes both face fluxes by the same amount. -/
theorem refit (g k l h r m n p u v a b x y farLeft farRight : ℝ) :
    let step := fun q =>
      let left := Sweep.normal g a l h m n u q
      let right := Sweep.normal g b h r n p q v
      (Touch.update m k farLeft left, Touch.update n k left right,
        Touch.update p k right farRight)
    let d := k*(y-x)/2
    (step y).1 = (step x).1 - d ∧
    (step y).2.1 = (step x).2.1 ∧
    (step y).2.2 = (step x).2.2 + d := by
  simp only [Sweep.normal,Touch.update]
  exact ⟨by ring,by ring,by ring⟩

end
end Water.Stress
