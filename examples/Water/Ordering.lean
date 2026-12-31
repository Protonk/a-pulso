import Water.Basin

/-! Ordering at one equal-thickness remap in the centre of a 3 by 3
basin. Depth and spacing start at one. In each slab the y velocity v
is constant across the grid. The x velocities in successive columns
are v, v, −v. Use r = dt/dx, no damping and no refit. Thicknesses and
momenta below are multiplied by the number of slabs. -/

namespace Water.Ordering
open Touch Sweep Basin
noncomputable section

def depth (r v : ℝ) := 1 + r*v

/-- The right face sends no water. The two y faces cancel. Water
from the left brings exactly the receiving slab's y velocity. -/
theorem centre (r v g a b c d : ℝ) :
    let l := massFlux v v a 1 1
    let m := massFlux v (-v) b 1 1
    let u := massFlux v v c 1 1
    let w := massFlux v v d 1 1
    let traction := fun q => 2*tangent Sweep.donor q 1 1 v v
    let pressure := fun s => normal g s 1 1 v v (v*v) (v*v)
    l = v ∧ m = 0 ∧
    1 + r*((l-m)+(u-w)) = depth r v ∧
    v + r*((traction l-traction m)+(pressure c-pressure d)) = depth r v * v := by
  dsimp only [massFlux, tangent, Sweep.donor, normal, depth]
  simp only [ite_self, div_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- All speeds in the examples have magnitude at most 7/4. -/
theorem clock {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1/16) :
    r * (2 * (7/4 + Real.sqrt (981/100))) ≤ 19/25 := by
  have wave : Real.sqrt (981/100) ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
  nlinarith

/-- Each half is a quarter followed by its reverse. List the slabs
from the interface outwards, so the first upper entry is the first
donor if the upper half overfills. -/
structure Profile where
  top : List ℝ
  bottom : List ℝ

def total (f : ℝ → ℝ) (q : List ℝ) := (q.map f).sum

theorem doubled (f : ℝ → ℝ) (q : List ℝ) :
    total f (q ++ q.reverse) = 2 * total f q := by
  simp [total, two_mul]

/-- Includes work from rest (f v = v²) and the quarter totals of
any face reading depending just on v and the common face speed. -/
def Matched (a b : Profile) : Prop :=
  ∀ f : ℝ → ℝ, total f a.top = total f b.top ∧ total f a.bottom = total f b.bottom

/-- One half of the provisional column and the excess above it. -/
def half (p : Profile) (r : ℝ) := total (depth r) p.top + total (depth r) p.bottom
def excess (p : Profile) (r : ℝ) := 2 * total (depth r) p.top - half p r

/-- Momentum carried by the first d units from the interface. After
each slab, translate the overlap interval to the next slab's origin. -/
def carried (r d : ℝ) : List ℝ → ℝ
  | [] => 0
  | v :: vs =>
    let width := overlap 0 (depth r v) 0 d
    width * v + carried r (d - width) vs

private theorem exhausted (r : ℝ) {d : ℝ} (hd : d ≤ 0) (vs : List ℝ) :
    carried r d vs = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have gone : overlap 0 (depth r v) 0 d = 0 := by
      rw [overlap, max_self, sub_zero, max_eq_left ((min_le_right _ _).trans hd)]
    simp [carried, gone, ih]

/-- These readings apply when the old upper half supplies the
lower one. We check the direction of exchange in each example. -/
def moved (p : Profile) (r : ℝ) :=
  carried r (excess p r) (p.top ++ p.top.reverse)

def momentum (r v : ℝ) := depth r v * v

def upper (p : Profile) (r : ℝ) :=
  (2 * total (momentum r) p.top - moved p r) / half p r

def lower (p : Profile) (r : ℝ) :=
  (2 * total (momentum r) p.bottom + moved p r) / half p r

def contact (p : Profile) (r : ℝ) :=
  contactBlend (tilt (Real.sqrt 2)) ((upper p r + lower p r)/2) ((upper p r - lower p r)/2)

def eight (swap : Bool) : Profile :=
  if swap then ⟨[7/4,5/4], [3/4,1/4]⟩ else ⟨[5/4,7/4], [1/4,3/4]⟩

theorem eight_match : Matched (eight false) (eight true) := by
  intro f
  simp [eight, total, add_comm]

theorem eight_values :
    let a := eight false
    let b := eight true
    let r : ℝ := 1/16
    excess a r = 1/8 ∧ excess b r = 1/8 ∧
    upper a r = 411/272 ∧ upper b r = 407/272 ∧
    lower a r = 143/272 ∧ lower b r = 147/272 := by
  norm_num [upper, lower, moved, excess, half, total, eight, carried, overlap, momentum, depth,
    max_def, min_def]

theorem eight_gap :
    let a := eight false
    let b := eight true
    let r : ℝ := 1/16
    upper a r - upper b r = 1/68 ∧
    contact a r - contact b r = (Real.sqrt 2 - 1)/68 := by
  obtain ⟨_, _, ua, ub, la, lb⟩ := eight_values
  dsimp only [contact, contactBlend, tilt]
  rw [ua, ub, la, lb]
  constructor <;> ring

/-! With 128 slabs the two orders even agree on the last upper
slab. Exchange the second and third slabs from the interface
and the matching pair in the reversed quarter. -/

def copies (q : List ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 => q ++ copies q n

private theorem copies_total (q : List ℝ) (n : ℕ) (f : ℝ → ℝ) :
    total f (copies q n) = n * total f q := by
  induction n with
  | zero => simp [copies, total]
  | succ n ih =>
    have add (a b) : total f (a ++ b) = total f a + total f b := by simp [total]
    rw [copies, add, ih]
    push_cast
    ring

def second (swap : Bool) : ℝ := if swap then 7/4 else 5/4

def deep (swap : Bool) : Profile :=
  ⟨5/4 :: second swap :: second (!swap) :: 7/4 :: copies [5/4,5/4,7/4,7/4] 7,
    copies [1/4,1/4,3/4,3/4] 8⟩

theorem deep_totals (swap : Bool) (f : ℝ → ℝ) :
    total f (deep swap).top = 16 * (f (5/4) + f (7/4)) ∧
    total f (deep swap).bottom = 16 * (f (1/4) + f (3/4)) := by
  have cons (v : ℝ) (vs : List ℝ) : total f (v::vs) = f v + total f vs := by simp [total]
  cases swap <;> simp only [deep, cons, copies_total] <;> simp [second, total] <;>
    constructor <;> ring

theorem deep_match : Matched (deep false) (deep true) := by
  intro f
  rw [(deep_totals false f).1, (deep_totals true f).1,
    (deep_totals false f).2, (deep_totals true f).2]
  exact ⟨rfl,rfl⟩

/-- Initial work per water density on nine unit cells. Both components
have speed magnitude v. The factor two from doubling each quarter
cancels against the slab count. -/
def work (p : Profile) :=
  9 * (total (· ^ 2) p.top + total (· ^ 2) p.bottom) /
    (total (fun _ => 1) p.top + total (fun _ => 1) p.bottom)

theorem from_rest (swap : Bool) :
    work (eight swap) = 189/16 ∧ work (deep swap) = 189/16 := by
  constructor
  · cases swap <;> norm_num [work, total, eight]
  obtain ⟨u, v⟩ := deep_totals swap (· ^ 2)
  obtain ⟨n, m⟩ := deep_totals swap (fun _ => 1)
  norm_num [work, u, v, n, m]

theorem deep_sizes (swap : Bool) (r : ℝ) :
    half (deep swap) r = 64*(1+r) ∧ excess (deep swap) r = 32*r := by
  obtain ⟨t, b⟩ := deep_totals swap (depth r)
  simp only [excess, half, t, b, depth]
  constructor <;> ring

/-- Width still needed after taking from the nearest donor. -/
def demand (r : ℝ) := 32*r - overlap 0 (depth r (5/4)) 0 (32*r)

theorem demand_eq {r : ℝ} (lo : 0 ≤ r) :
    demand r = max 0 (123*r - 4) / 4 := by
  have pos : 0 ≤ min (depth r (5/4)) (32*r) := le_min (by unfold depth; positivity) (by positivity)
  rw [demand, overlap, max_self, sub_zero, max_eq_right pos, depth]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem enters {r : ℝ} (lo : 0 ≤ r) : 0 < demand r ↔ 4/123 < r := by
  rw [demand_eq lo, div_pos_iff_of_pos_right (by norm_num), lt_max_iff, or_iff_right (lt_irrefl _)]
  constructor <;> intro h <;> linarith

/-- The second slab supplies the remaining width in full on the
stated clock range. No third donor crosses the interface. -/
theorem second_overlap {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1/16) (swap : Bool) :
    overlap 0 (depth r (second swap)) 0 (demand r) = demand r := by
  have hd : 0 ≤ demand r := by rw [demand_eq lo]; positivity
  have fits : demand r ≤ depth r (second swap) := by
    rw [demand_eq lo, depth]
    have h : 0 ≤ second swap := by cases swap <;> norm_num [second]
    have bound : max 0 (123*r-4) ≤ 4 := max_le (by norm_num) (by linarith)
    linarith [mul_nonneg lo h]
  rw [overlap, max_self, sub_zero, min_eq_right fits, max_eq_right hd]

private theorem deep_moved {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1/16) (swap : Bool) :
    moved (deep swap) r =
      overlap 0 (depth r (5/4)) 0 (32*r) * (5/4) + demand r * second swap := by
  have tail (vs : List ℝ) :
      carried r (demand r) (second swap :: vs) = demand r * second swap := by
    rw [carried, second_overlap lo hi, sub_self, exhausted _ le_rfl, add_zero]
  rw [moved, (deep_sizes swap r).2]
  simp only [deep, List.cons_append]
  rw [carried]
  exact congrArg (_ + ·) (tail _)

/-- Signed upper velocity difference before damping, in real arithmetic. -/
theorem deep_gap {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1/16) :
    upper (deep false) r - upper (deep true) r =
      max 0 (123*r - 4) / (512*(1+r)) := by
  have pos : 0 < 1+r := by positivity
  rw [upper, upper, (deep_match (momentum r)).1, (deep_sizes false r).1,
    (deep_sizes true r).1, deep_moved lo hi, deep_moved lo hi, demand_eq lo]
  simp only [second, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

theorem separates {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1/16) :
    upper (deep true) r < upper (deep false) r ↔ 4/123 < r := by
  rw [← sub_pos, deep_gap lo hi, div_pos_iff_of_pos_right (by positivity),
    lt_max_iff, or_iff_right (lt_irrefl _)]
  constructor <;> intro h <;> linarith

end
end Water.Ordering
