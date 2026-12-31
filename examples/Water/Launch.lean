import Water.Pushes

/-! First mass update of the flat, sealed basin in waterworks/pushes.ml.
Use one slab at a time. As in Basin.collect, multiply its mass flux
by the slab count, so the depth in the face formula is the full h. -/

namespace Water.Launch
open Real Touch
noncomputable section

def angle (n i : ℕ) : ℝ := (i + 1/2) * (π/n)

/-- On either axis the normal velocity is A times the sine at the
cell centre. Face i is just before cell i. -/
def face (n i : ℕ) (h A speed : ℝ) :=
  massFlux (h * (A * sin (angle n i - π/n))) (h * (A * sin (angle n i))) speed h h

/-- Extending the sine to the two ghost cells reverses the normal
velocity. These faces give the zero mass flux used at the walls. -/
theorem walls {n : ℕ} (hn : 0 < n) (h A a b : ℝ) :
    face n 0 h A a = 0 ∧ face n n h A b = 0 := by
  have first : angle n 0 = π/n/2 := by simp [angle]; ring
  have last : angle n n = π/n/2 + π := by unfold angle; field_simp; ring
  unfold face massFlux
  rw [first, last, show π/n/2 - π/n = -(π/n/2) by ring,
    show π/n/2 + π - π/n = π - π/n/2 by ring, sin_neg, sin_pi_sub, sin_add_pi]
  constructor <;> ring

/-- Outgoing minus incoming, before division by the grid spacing. -/
def net (n i : ℕ) (h A a b : ℝ) := face n (i+1) h A b - face n i h A a

theorem net_eq (n i : ℕ) (h A a b : ℝ) :
    net n i h A a b = h * A * cos (angle n i) * sin (π/n) := by
  have next : angle n (i+1) = angle n i + π/n := by unfold angle; push_cast; ring
  unfold net face massFlux
  rw [next, add_sub_cancel_right, sin_add, sin_sub]
  ring

/-- On a 2n by n grid, w includes the slab weight, the two cell
average factors and 1/8. Multiply the original x velocity by k.
Setting k to one gives the residual of the original launch. -/
def divergence (n i j : ℕ) (h w k a b c d : ℝ) :=
  net (2*n) i h (2*w*k*cos (angle n j)) a b +
    net n j h (-w*cos (angle (2*n) i)) c d

theorem residual {n : ℕ} (hn : 0 < n) (i j : ℕ) (h w k a b c d : ℝ) :
    divergence n i j h w k a b c d =
      2*h*w*cos (angle (2*n) i)*cos (angle n j)*sin (π/(2*n))*(k - cos (π/(2*n))) := by
  have twice : π/n = 2*(π/(2*n)) := by field_simp
  rw [divergence, net_eq, net_eq, twice, sin_two_mul]
  push_cast
  ring

/-- Every provisional slab keeps its initial thickness on this step.
Neither the normal momentum flux nor any later step is constrained. -/
theorem corrected {n : ℕ} (hn : 0 < n) (i j : ℕ) (h w a b c d : ℝ) :
    divergence n i j h w (cos (π/(2*n))) a b c d = 0 := by
  rw [residual hn, sub_self, mul_zero]

open Pushes Finset

/-- Thickness of m provisional donors out of 2m slabs, for ratio
r = dt/dx and net outward flux q evaluated at each slab's weight. -/
def thickness (m : ℕ) (h r : ℝ) (q : ℝ → ℝ) (f : ℕ → ℝ) :=
  mean m (fun l => h - r * q (f l)) / 2

/-- Excess of the upper donors over the upper recipients. Here w
contains just the two cell average factors and 1/8. The signed
perturbation s drops out even for the original launch (k = 1). -/
theorem shift {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (i j : ℕ) (h w k a b c d r s : ℝ) :
    let q := fun z => divergence n i j h (w*z) k a b c d
    let u := thickness m h r q (upper m s)
    let l := thickness m h r q (lower m s)
    u - (u+l)/2 = -r * tilt (√2) * divergence n i j h w k a b c d / 2 := by
  let D := divergence n i j h w k a b c d
  have linear (z : ℝ) : divergence n i j h (w*z) k a b c d = D*z := by
    unfold D
    rw [residual hn, residual hn]
    ring
  have half (f : ℕ → ℝ) :
      thickness m h r (fun z => divergence n i j h (w*z) k a b c d) f =
      (h - r * (D * mean m f)) / 2 := by
    simp only [thickness, mean, linear, sum_sub_distrib, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul]
    field_simp
  have top : mean m (upper m s) = 1 + tilt (√2) :=
    (balanced hm (zero_sum hm 0) _ s).1
  have bottom : mean m (lower m s) = 1 - tilt (√2) :=
    (balanced hm (zero_sum hm 2) _ s).1
  dsimp only
  rw [half, half, top, bottom]
  unfold D
  ring

end
end Water.Launch
