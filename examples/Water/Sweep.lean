import Water.Face
import Water.Touch
import Water.Arrival

/-! One directional sweep of the two-layer approximation. A face is
oriented from left to right. Values in a single layer are doubled to
match the depth h and the momentum convention m ± s. -/

namespace Water.Sweep

section Arithmetic
variable {R : Type} [Add R] [Mul R]

def speed (absolute root : R → R) (g h u v : R) :=
  absolute u + absolute v + root (g*h)

variable [Sub R] [Div R] [OfNat R 2]

/-- x and y are the two advective stresses. -/
def normal (g a h H m M x y : R) :=
  (x + y + g/2*(h*h + H*H) - a*(M-m))/2

def shear (a u U s S : R) :=
  s*u + S*U - a/2*(S-s)

/-- q is twice the signed layer discharge. Select the tangent
velocity on the side the water leaves. -/
def tangent (upwind : R → R → R → R) (q h H l r : R) :=
  q/2 * upwind q (l/h) (r/H)
end Arithmetic

noncomputable section
open Touch Real

def donor (q left right : ℝ) := if 0 < q then left else right

/-- Both directions of travel, including a stationary face. -/
theorem tangent_eq (q h H l r : ℝ) :
    tangent donor q h H l r = Arrival.incoming q (l/h) - Arrival.incoming (-q) (r/H) := by
  unfold tangent donor Arrival.incoming
  rcases lt_trichotomy q 0 with lt|eq|gt
  · simp only [if_neg (not_lt.mpr lt.le), if_pos (neg_pos.mpr lt)]; ring
  · simp [eq]
  simp only [if_pos gt, if_neg (not_lt.mpr (neg_nonpos.mpr gt.le))]; ring

theorem layers (m s M S a h H : ℝ) :
    massFlux m M a h H + middle s S = massFlux (m+s) (M+S) a h H ∧
    massFlux m M a h H - middle s S = massFlux (m-s) (M-S) a h H := by
  unfold massFlux middle
  constructor <;> ring

/-- The same normal pressure and numerical speed act on both layers.
The shear part of the stress survives even at zero mean current. -/
theorem momenta (g a h H m M s S : ℝ) (hh : 0 < h) (hH : 0 < H) :
    let x := flux m s (m/h) (s/h)
    let y := flux M S (M/H) (S/H)
    let n := normal g a h H m M x y
    let e := shear a (m/h) (M/H) s S
    let layer := fun l r => normal g a h H l r (l*(l/h)) (r*(r/H))
    n + e = layer (m+s) (M+S) ∧ n - e = layer (m-s) (M-S) := by
  simp only [flux,normal,shear]
  constructor <;> field_simp <;> ring

/-- The pool's live face reduces to the two-tap test at a resting receiver. -/
theorem into_rest (g d h u v : ℝ) :
    let m := h * middle u v
    let s := h * middle u (-v)
    let a := max (Real.sqrt (g*d)) (speed abs Real.sqrt g h (m/h) (s/h))
    normal g a h d m 0 (flux m s (m/h) (s/h)) 0 = Face.normal g d h u v := by
  simp only [Face.normal,normal,speed]
  ring

/-- Mirrored velocities seal each layer. The normal stress remains. -/
theorem mirror (g a h m s : ℝ) :
    massFlux m (-m) a h h = 0 ∧ middle s (-s) = 0 ∧
    normal g a h h m (-m) (flux m s (m/h) (s/h)) (flux (-m) (-s) (-m/h) (-s/h)) =
      flux m s (m/h) (s/h) + g/2*(h*h) + a*m := by
  simp only [massFlux,normal,middle,flux]
  refine ⟨?_,?_,?_⟩ <;> ring

private theorem covers {g a h m s : ℝ} (hh : 0 < h)
    (ha : speed abs Real.sqrt g h (m/h) (s/h) ≤ a) :
    |m+s| ≤ a*h ∧ |m-s| ≤ a*h := by
  have hsum : |m| + |s| ≤ a*h := by
    rw [← div_le_iff₀ hh,add_div,← abs_of_pos hh,← abs_div,← abs_div]
    exact le_trans (le_add_of_nonneg_right (sqrt_nonneg _)) ha
  exact ⟨(abs_add_le _ _).trans hsum,(abs_sub _ _).trans hsum⟩

/-- Retain a positive part of the central depth. The two neighbour
contributions are nonnegative, including at a mirrored boundary. -/
private theorem wet {l h r a b L R dt : ℝ} (m : ℝ)
    (hh : 0 < h) (hd : 0 ≤ dt) (ca : dt*a < 1) (cb : dt*b < 1)
    (left : |L| ≤ a*l) (right : |R| ≤ b*r) :
    0 < update h dt (massFlux L m a l h) (massFlux m R b h r) := by
  have stay : 0 < h*(1 - (dt*a + dt*b)/2) := mul_pos hh (by linarith)
  have supply : 0 ≤ dt/2 * ((a*l + L) + (b*r - R)) :=
    mul_nonneg (by positivity) (by linarith [(abs_le.mp left).1,(abs_le.mp right).2])
  unfold update massFlux
  linarith

/-- The accepted Courant bound protects both provisional layer depths
before donor exchange, even for opposing layer currents. -/
theorem layers_positive {g l h r a b dt L S R T : ℝ} (m s : ℝ)
    (hl : 0 < l) (hh : 0 < h) (hr : 0 < r) (hd : 0 ≤ dt)
    (left : speed abs Real.sqrt g l (L/l) (S/l) ≤ a)
    (right : speed abs Real.sqrt g r (R/r) (T/r) ≤ b)
    (ca : dt*a < 1) (cb : dt*b < 1) :
    let depth := update h dt (massFlux L m a l h) (massFlux m R b h r)
    let excess := dt*(middle S s - middle s T)
    |excess| < depth := by
  obtain ⟨lu,ld⟩ := covers hl left
  obtain ⟨ru,rd⟩ := covers hr right
  have u := wet (m+s) hh hd ca cb lu ru
  have d := wet (m-s) hh hd ca cb ld rd
  rw [← (layers L S m s a l h).1,← (layers m s R T b h r).1] at u
  rw [← (layers L S m s a l h).2,← (layers m s R T b h r).2] at d
  simp only [update] at u d ⊢
  rw [abs_lt]
  constructor <;> linarith

end
end Water.Sweep
