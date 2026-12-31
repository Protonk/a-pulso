import Water

/-! Angular impulse from a transverse momentum flux on a rectangular
grid of square cells. Isolate this term before exchange, spilling or
mixing. Other forces, including normal reactions at walls, have their
own moments. The formulas below are exact over the reals. -/

namespace Water.Torque

section Arithmetic
variable {R : Type} [Add R] [Div R] [OfNat R 2]

/-- The four cell values around a vertex in row order. -/
def corner (a b c d : R) := middle (middle a b) (middle c d)

/-- The arguments are sums along the four outside rows or columns. -/
def edge [Sub R] (left right top bottom : R) :=
  middle top bottom - middle left right

/-- An x face carries y momentum and a y face carries x momentum.
The coordinates increase rightwards and downwards in cell units. -/
def turn [Sub R] [Mul R] (x y left right top bottom : R) :=
  x*(left-right) - y*(top-bottom)
end Arithmetic

open Finset
noncomputable section

abbrev Grid := ℕ → ℕ → ℝ

/-- The cells run from (0,0) to (n,m), inclusive. X i j is the
left face of (i,j), Y i j its top face. Multiply by dt times the
cell area to obtain the angular impulse per unit density. -/
def moment (n m : ℕ) (x y : ℝ) (X Y : Grid) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
    turn (x+i) (y+j) (X i j) (X (i+1) j) (Y i j) (Y i (j+1))

private theorem line (n : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), (x+i)*(f i - f (i+1)) =
      (∑ i ∈ range n, f (i+1)) + x*f 0 - (x+n)*f (n+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => f (i+1))]
    push_cast
    ring

/-- Each internal transfer acts with a unit lever arm, regardless
of the origin. Only the two outer faces of each line are sealed. -/
theorem faces (n m : ℕ) (x y : ℝ) (X Y : Grid)
    (hx : ∀ j, X 0 j = 0 ∧ X (n+1) j = 0)
    (hy : ∀ i, Y i 0 = 0 ∧ Y i (m+1) = 0) :
    moment n m x y X Y =
      (∑ j ∈ range (m+1), ∑ i ∈ range n, X (i+1) j) -
      (∑ i ∈ range (n+1), ∑ j ∈ range m, Y i (j+1)) := by
  simp only [moment, turn, sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simpa [(hx j).1, (hx j).2] using line n x (fun i => X i j)
  · refine sum_congr rfl fun i _ => ?_
    simpa [(hy i).1, (hy i).2] using line m y (Y i)

/-- Arithmetic mean on an internal face between neighbours.
The mirrors have zero transverse flux. -/
def face (n : ℕ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => if i < n then middle (q i) (q (i+1)) else 0

private theorem pairs (n : ℕ) (q : ℕ → ℝ) :
    ∑ i ∈ range n, middle (q i) (q (i+1)) =
      (∑ i ∈ range (n+1), q i) - middle (q 0) (q n) := by
  induction n with
  | zero => simp [middle]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ q (n+1)]
    unfold middle
    ring

private theorem along (n : ℕ) (q : ℕ → ℝ) :
    ∑ i ∈ range n, face n q (i+1) =
      (∑ i ∈ range (n+1), q i) - middle (q 0) (q n) := by
  rw [← pairs]
  exact sum_congr rfl fun _ hi => if_pos (mem_range.mp hi)

/-- Even for a symmetric stress field the two sets of face samples
can give different sums. Each edge cell lacks one half contribution,
and at a corner the missing contributions cancel. -/
theorem edge_defect (n m : ℕ) (x y : ℝ) (q : Grid) :
    moment n m x y (fun i j => face n (fun k => q k j) i)
      (fun i j => face m (q i) j) =
    edge (∑ j ∈ range (m+1), q 0 j) (∑ j ∈ range (m+1), q n j)
      (∑ i ∈ range (n+1), q i 0) (∑ i ∈ range (n+1), q i m) := by
  rw [faces n m x y _ _ (by simp [face]) (by simp [face])]
  simp only [along, sum_sub_distrib, edge, middle, ← sum_div, sum_add_distrib]
  rw [sum_comm]
  ring

private theorem ends (n : ℕ) (q : ℕ → ℝ) (hq : q 0 = 0 ∧ q (n+1) = 0) :
    ∑ i ∈ range (n+1), middle (q i) (q (i+1)) =
      ∑ i ∈ range n, q (i+1) := by
  rw [pairs, sum_range_succ q (n+1), sum_range_succ' q n]
  simp [middle, hq.1, hq.2]

/-- Apply each transfer where it crosses the face. Its extra lever
arm relative to the cell centre is half a grid spacing. -/
theorem at_faces (x y l r t b : ℝ) :
    turn x y l r t b + edge l r t b =
      (x-1/2)*l - (x+1/2)*r - ((y-1/2)*t - (y+1/2)*b) := by
  unfold turn edge middle
  ring

/-- Keeping the moment about each cell centre cancels the resolved
change for arbitrary transverse transfers through internal faces. -/
theorem with_offsets (n m : ℕ) (x y : ℝ) (X Y : Grid)
    (hx : ∀ j, X 0 j = 0 ∧ X (n+1) j = 0)
    (hy : ∀ i, Y i 0 = 0 ∧ Y i (m+1) = 0) :
    moment n m x y X Y + (∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
      edge (X i j) (X (i+1) j) (Y i j) (Y i (j+1))) = 0 := by
  have ex : (∑ i ∈ range (n+1), ∑ j ∈ range (m+1), middle (X i j) (X (i+1) j)) =
      ∑ j ∈ range (m+1), ∑ i ∈ range n, X (i+1) j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => ends n (fun i => X i j) (hx j)
  have ey : (∑ i ∈ range (n+1), ∑ j ∈ range (m+1), middle (Y i j) (Y i (j+1))) =
      ∑ i ∈ range (n+1), ∑ j ∈ range m, Y i (j+1) :=
    sum_congr rfl fun i _ => ends m (Y i) (hy i)
  rw [faces n m x y X Y hx hy]
  simp only [edge, sum_sub_distrib, ex, ey]
  ring

/-- One corner value supplies the two x faces and the two y faces
that meet there. Each internal corner therefore enters each total
exactly once. The corner values need not arise from a smooth field. -/
theorem shared (n m : ℕ) (x y : ℝ) (c : Grid)
    (hx : ∀ j, c 0 j = 0 ∧ c (n+1) j = 0)
    (hy : ∀ i, c i 0 = 0 ∧ c i (m+1) = 0) :
    moment n m x y (fun i j => middle (c i j) (c i (j+1)))
      (fun i j => middle (c i j) (c (i+1) j)) = 0 := by
  rw [faces n m x y _ _ (by simp [middle, fun j => (hx j).1, fun j => (hx j).2])
    (by simp [middle, fun i => (hy i).1, fun i => (hy i).2]), sub_eq_zero]
  rw [sum_comm, sum_comm (s := range (n+1))]
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range m, c (i+1) (j+1) :=
      sum_congr rfl fun _ _ => ends _ _ (hy _)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (ends _ (fun i => c i (j+1)) (hx _)).symm

/-- The corner construction with the same scalar arithmetic as the
experiment. Any vertex on a mirror has value zero. -/
def vertex (n m : ℕ) (q : Grid) (i j : ℕ) : ℝ :=
  if 0 < i ∧ i ≤ n ∧ 0 < j ∧ j ≤ m then
    corner (q (i-1) (j-1)) (q i (j-1)) (q (i-1) j) (q i j)
  else 0

theorem corner_balance (n m : ℕ) (x y : ℝ) (q : Grid) :
    let c := vertex n m q
    moment n m x y (fun i j => middle (c i j) (c i (j+1)))
      (fun i j => middle (c i j) (c (i+1) j)) = 0 :=
  shared n m x y (vertex n m q) (by simp [vertex]) (by simp [vertex])

/-- Six cell centres around an interior x face. Interchange the
coordinates for a y face. Distances are in grid spacings. -/
def sample (q : ℝ → ℝ → ℝ) (x y : ℝ) :=
  let l := x-1/2
  let r := x+1/2
  middle (corner (q l (y-1)) (q r (y-1)) (q l y) (q r y))
    (corner (q l y) (q r y) (q l (y+1)) (q r (y+1)))

theorem affine (a b c x y : ℝ) :
    sample (fun i j => a + b*i + c*j) x y = a + b*x + c*y := by
  unfold sample corner middle
  ring

/-- A quadratic stress, as in the core of the strain experiment, gains
a constant face offset. This disappears in the first force. -/
theorem quadratic (a b c d e f x y : ℝ) :
    let q := fun i j => a + b*i + c*j + d*i^2 + e*i*j + f*j^2
    sample q x y = middle (q (x-1/2) y) (q (x+1/2) y) + f/2 := by
  simp only [sample, corner, middle]
  ring

theorem quadratic_force (a b c d e f x y : ℝ) :
    let q := fun i j => a + b*i + c*j + d*i^2 + e*i*j + f*j^2
    sample q (x-1/2) y - sample q (x+1/2) y = -(b + 2*d*x + e*y) := by
  dsimp only
  rw [quadratic a b c d e f (x-1/2) y, quadratic a b c d e f (x+1/2) y]
  unfold middle
  ring

/-- At the first row a zero wall vertex reproduces the affine field
only when the extrapolated wall value q - b/2 itself vanishes. -/
theorem wall_affine (q a b : ℝ) :
    middle 0 (corner (q-a) (q+a) (q-a+b) (q+a+b)) = q ↔ q - b/2 = 0 := by
  unfold corner middle
  constructor <;> intro h <;> linarith

/-- Alternating rows can disappear entirely from the corner rule. -/
theorem alternating (a b : ℝ) :
    middle (corner (-a) (-b) a b) (corner a b (-a) (-b)) = 0 := by
  unfold corner middle
  ring

end
end Water.Torque
