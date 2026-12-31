import Water.Touch

/-! A packet which leaves through one face carries the upper layer's
tangential velocity. Use its landing and the surviving mean at the end
of the emission tick to recover the surviving contrast. No second pool
or matching patch is involved. Volumes and the mixing clock are given. -/

namespace Water.Spill
open Real

section Arithmetic
variable {R : Type} [Add R] [Sub R] [Mul R] [Div R]

-- These two formulas also run in ordinary play.
def refill (depth mean shear lost away : R) :=
  shear + (lost * (mean - shear) / depth - away)

def landing (start travel velocity : R) := start + travel * velocity

-- b is the depth remaining, l is the depth lost.
def fraction (b l : R) := (b-l)/(b+l)
def divisor (c d r : R) := c+d-d*r
def weight (c d r : R) := d-(c-d)*r
def determinant (c d : R) := (c+d)*(c-d)-d*d

def decode (c d r m v : R) :=
  (weight c d r * m + determinant c d * r * v) / divisor c d r

def radius (absolute : R → R) (c d r μ ν : R) :=
  (absolute (weight c d r) * μ + absolute (determinant c d * r) * ν) / divisor c d r

def driftError (absolute : R → R) (travel v dx dt : R) :=
  (dx + absolute v * dt) / (travel - dt)
end Arithmetic

noncomputable section

/-- The packet and the column obey different clocks. Here a landing
coordinate and a duration, each known to a tolerance, bound the speed. -/
theorem flight {start travel v x t dx dt : ℝ}
    (time : |travel-t| ≤ dt) (span : dt < t)
    (position : |landing start travel v - x| ≤ dx) :
    let w := (x-start)/t
    |v-w| ≤ driftError abs t w dx dt := by
  intro w
  have ht : 0 < t := lt_of_le_of_lt ((abs_nonneg _).trans time) span
  have lo : t-dt ≤ travel := by linarith [(abs_le.mp time).1]
  have pos := (sub_pos.mpr span).trans_le lo
  have id : (v-w)*travel = (landing start travel v-x) - w*(travel-t) := by
    unfold landing w
    field_simp
    ring
  apply (le_div_iff₀ (sub_pos.mpr span)).mpr
  refine (mul_le_mul_of_nonneg_left lo (abs_nonneg _)).trans ?_
  rw [← abs_of_pos pos, ← abs_mul, id]
  refine (abs_sub _ _).trans (add_le_add position ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left time (abs_nonneg _)

/-- Track one component through a refill. At a corner, sum the lost
depth and the outgoing momentum over both faces before applying this
identity. The lower layer gives the upper layer half the lost depth
at its own velocity, even when the entire upper half spills. -/
theorem refill_momenta (h M S lost away : ℝ) :
    let upper := (M+S)/2
    let lower := (M-S)/2
    let transfer := lower * lost / h
    let M' := M - away
    let S' := refill h M S lost away
    (M'+S')/2 = upper - away + transfer ∧ (M'-S')/2 = lower - transfer := by
  dsimp [refill]
  constructor <;> ring

/-- M and S are momenta before the release, v is the packet's speed
parallel to the rim. The exported momentum in this direction is l*v.
Divide the remaining momenta by b before using the mixing law. -/
theorem after_spill {b l : ℝ} (hb : 0 < b) (hl : 0 ≤ l) (M S : ℝ) :
    let v := (M+S)/(b+l)
    refill (b+l) M S l (l*v) / b = fraction b l * (v - (M-l*v)/b) := by
  have h : 0 < b+l := by positivity
  dsimp [refill, fraction]
  field_simp
  ring

theorem fraction_bounds {b l : ℝ} (hb : 0 < b) (hl : 0 ≤ l) (cap : l ≤ b) :
    fraction b l ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 < b+l := by positivity
  exact ⟨div_nonneg (sub_nonneg.mpr cap) h.le, (div_le_one h).mpr (by linarith)⟩

/-- The exact two-mode heat step never makes this inversion singular,
even if the spill used up the entire upper half. -/
theorem heat {t r : ℝ} (ht : 0 ≤ t) (hr : r ≤ 1) :
    let a := slow exp t
    let b := fast exp t
    let c := middle a b
    let d := crossWeight (√2) a b
    0 < divisor c d r ∧ determinant c d = a*b := by
  intro a b c d
  have hc : 0 < c := by unfold c middle a b slow fast; positivity
  have hd : 0 ≤ d := by
    have sub : 0 ≤ a-b := sub_nonneg.mpr (exp_le_exp.mpr (by linarith))
    unfold d crossWeight
    positivity
  constructor
  · unfold divisor
    linarith [mul_le_mul_of_nonneg_left hr hd]
  · unfold determinant c d middle crossWeight
    ring_nf
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring

/-- The two measurements are made on opposite sides of the mixing step. -/
theorem recover {m s c d r v : ℝ} (h : s = r*(v-m)) (pos : 0 < divisor c d r) :
    shearStep c d m s = decode c d r (meanStep c d m s) v := by
  unfold decode
  rw [eq_div_iff pos.ne', h]
  unfold shearStep meanStep divisor determinant weight
  ring

theorem certificate {m s c d r v M w μ ν : ℝ}
    (h : s = r*(v-m)) (pos : 0 < divisor c d r)
    (mean : |meanStep c d m s - M| ≤ μ) (packet : |v-w| ≤ ν) :
    |shearStep c d m s - decode c d r M w| ≤ radius abs c d r μ ν := by
  rw [recover h pos, decode, decode, ← sub_div, abs_div, abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left mean (abs_nonneg _))
    (mul_le_mul_of_nonneg_left packet (abs_nonneg _))

end
end Water.Spill
