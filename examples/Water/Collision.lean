import Water.Stress
import Water.Fifth

/-! Mean momentum delivered to a still middle cell by one normal sweep.
The neighbours have half-column velocities (1,0) and (0,-1). The two
preparations below are isolated column profiles, not an assertion that
the three neighbouring cells together solve the periodic equations. -/

namespace Water.Collision
open APulso Toromi Toromi.SuccessorProcedure Toromi.TorusSeries Real Surface
noncomputable section

/-- Shared depth h, time / cell width k, left and right numerical
speeds u,v and column mean squares l,r. Stop before viscous mixing. -/
def received (g h k u v l r : ℝ) :=
  Touch.update 0 k (Sweep.normal g u h h (h/2) 0 (h*l) 0)
    (Sweep.normal g v h h 0 (-(h/2)) 0 (h*r))

theorem received_eq (g h k u v l r : ℝ) :
    received g h k u v l r = k*h/2 * (l-r + (u-v)/2) := by
  unfold received Touch.update Sweep.normal
  ring

theorem slabs (g h k speed : ℝ) : received g h k speed speed
    (flux (1/2) (1/2) (1/2) (1/2)) (flux (-1/2) (1/2) (-1/2) (1/2)) = 0 := by
  rw [received_eq]
  unfold flux
  ring

def load (p : State) := square p / (π/2)

theorem base (a b : ℝ) : load (Column.profile a b) = Stress.meanSquare a b := by
  rw [load,Stress.square]
  field_simp

theorem change (a b q : ℝ) :
    load (adjusted a b q) = load (Column.profile a b) + 3*b*q + 17*q^2 := by
  have h := square_change a b q
  unfold load
  field_simp
  linarith

end

def shift {R : Type} [Sub R] [Mul R] [Div R] [OfNat R 3] [OfNat R 34] (l r : R) :=
  3*(r-l)/34

noncomputable section

def sumAt (u v : State) (x : ℝ) :=
  (velocity u.val 2 ![x,0,0]).re + (velocity v.val 2 ![x,0,0]).re

/-- Information available about the two donors, including the entire
sum profile and their combined square. -/
def observations (u v : State) :=
  (Column.measure u, Column.measure v, sumAt u v, load u + load v)

theorem same (a b c d : ℝ) :
    let q := shift b d
    observations (adjusted a b q) (adjusted c d (-q)) =
      observations (Column.profile a b) (Column.profile c d) := by
  intro q
  rw [observations, observations, unchanged, unchanged, change, change]
  have sameSum : sumAt (adjusted a b q) (adjusted c d (-q)) =
      sumAt (Column.profile a b) (Column.profile c d) := by
    funext x
    rw [sumAt,sumAt,Surface.read,Surface.read]
    ring
  rw [sameSum]
  unfold q shift
  congr 3
  ring

def left := amplitudes (1/2) (1/2)
def right := amplitudes (-1/2) (1/2)
def q₀ := shift left.2 right.2
def pair (q : ℝ) := (adjusted left.1 left.2 q, adjusted right.1 right.2 (-q))

theorem measured (q : ℝ) :
    Column.measure (pair q).1 = (1/2,1/2) ∧ Column.measure (pair q).2 = (-1/2,1/2) := by
  simp only [pair,unchanged,left,right,read_amplitudes,and_self]

theorem indistinguishable : observations (pair 0).1 (pair 0).2 =
    observations (pair q₀).1 (pair q₀).2 := by
  simp only [pair,q₀,same]
  rw [observations,observations,unchanged,unchanged,change,change]
  have atZero (a b c d : ℝ) : sumAt (adjusted a b 0) (adjusted c d (-0)) =
      sumAt (Column.profile a b) (Column.profile c d) := by
    funext x
    rw [sumAt,sumAt,Surface.read,Surface.read]
    ring
  rw [atZero]
  simp [Column.moments]

def difference (q : ℝ) := load (pair q).1 - load (pair q).2

theorem differences :
    difference 0 = π^2*(5-4*√2)/32 ∧
    difference q₀ = π^2*(89-55*√2)/1088 := by
  simp only [difference,pair,change,base,q₀,shift,left,right,amplitudes,
    reconstruct,tilt,Stress.meanSquare]
  have two := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have three : (√2)^3 = 2 * √2 := by rw [pow_succ, two]
  constructor <;> ring_nf <;> rw [two,three] <;> ring

/-- The halfway preparation still fixes both half-column averages.
Unlike the endpoints, it reduces the combined mean square. -/
theorem halfway :
    difference (q₀/2) = π^2*(259-191*√2)/2176 ∧
    load (pair (q₀/2)).1 + load (pair (q₀/2)).2 =
      load (pair 0).1 + load (pair 0).2 - 17*q₀^2/2 := by
  have linear : difference (q₀/2) = (difference 0 + difference q₀)/2 := by
    simp only [difference,pair,change]
    ring
  constructor
  · rw [linear,differences.1,differences.2]
    ring
  simp only [pair,change,q₀,shift]
  ring

/-- Exact threshold for numerical damping to turn this negative
transfer positive. The speed gap itself is measured in the strip. -/
theorem speed_gap (g u v : ℝ) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    let q := q₀/2
    let read := fun a b => received g h k a b (load (pair q).1) (load (pair q).2)
    read u u < 0 ∧ (0 < read u v ↔ π^2*(191*√2-259)/1088 < u-v) := by
  have bound : 259 < 191*√2 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg (2:ℝ)]
  have pos : 0 < k*h/2 := by positivity
  simp only [received_eq]
  change k*h/2 * (difference (q₀/2) + (u-u)/2) < 0 ∧
    (0 < k*h/2 * (difference (q₀/2) + (u-v)/2) ↔ _)
  rw [halfway.1,sub_self,zero_div,add_zero]
  constructor
  · exact mul_neg_of_pos_of_neg pos (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr bound)) (by norm_num))
  rw [mul_pos_iff_of_pos_left pos]
  constructor <;> intro hgap <;> linarith

/-- Even the direction of this first transfer is undecided by observations. -/
theorem opposite (g speed : ℝ) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    let read := fun q => received g h k speed speed (load (pair q).1) (load (pair q).2)
    read 0 < 0 ∧ 0 < read q₀ := by
  have lower : 5 < 4*√2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg (2:ℝ)]
  have upper : 55*√2 < 89 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  simp only [received_eq,sub_self,zero_div,add_zero]
  change k*h/2 * difference 0 < 0 ∧ 0 < k*h/2 * difference q₀
  rw [differences.1,differences.2]
  exact ⟨mul_neg_of_pos_of_neg (by positivity)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr lower)) (by norm_num)),
    by have := sub_pos.mpr upper; positivity⟩

end
end Water.Collision
