import Water.DepthProbe

/-! Push still water with a common horizontal velocity times a vertical
weight. Each half has n equal slabs. Average the perturbation onto each
slab before computing the work, as in waterworks/pushes.ml. -/

namespace Water.Pushes
open Real Finset
noncomputable section

def mean (n : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range n, f i) / n

/-- On one half the base weight w is constant. The cross term vanishes
for any perturbation with zero sum, leaving the cost of its square. -/
theorem balanced {n : ℕ} (hn : 0 < n) {f : ℕ → ℝ} (hf : ∑ i ∈ range n, f i = 0)
    (w s : ℝ) :
    mean n (fun i => w + s*f i) = w ∧
    mean n (fun i => (w + s*f i)^2) = w^2 + s^2*mean n (fun i => f i ^ 2) := by
  have expand (i : ℕ) : (w + s*f i)^2 = w^2 + (2*w*s)*f i + s^2*f i^2 := by ring
  have pos : (n : ℝ) ≠ 0 := by positivity
  simp only [mean, expand, sum_add_distrib, ← mul_sum, hf, sum_const, card_range, nsmul_eq_mul]
  constructor <;> field_simp <;> ring

/-- Count the starting offset k in quarters, so k = 0 and 2 give the
upper and lower half respectively. -/
def cut (n k i : ℕ) : ℝ := k*π/8 + i*(π/(4*n))

def slab (n k i : ℕ) :=
  Stress.average (DepthProbe.profile (1/32) 0) (cut n k i) (cut n k (i+1))

theorem zero_sum {n : ℕ} (hn : 0 < n) (k : ℕ) : ∑ i ∈ range n, slab n k i = 0 := by
  have width (i : ℕ) : cut n k (i+1) - cut n k i = π/(4*n) := by
    unfold cut
    push_cast
    ring
  have first : cut n k 0 = k*π/8 := by simp [cut]
  have last : cut n k n = ↑(k+2)*π/8 := by
    unfold cut
    push_cast
    field_simp
    ring
  have h := DepthProbe.hidden (1/32) k (k+2)
  rw [Stress.average, div_eq_zero_iff] at h
  have size : ↑(k+2)*π/8 - k*π/8 ≠ (0:ℝ) := by
    push_cast
    linarith [pi_pos]
  have c : Continuous (DepthProbe.profile (1/32) 0) := by unfold DepthProbe.profile; fun_prop
  simp only [slab, Stress.average, width]
  rw [← Finset.sum_div, intervalIntegral.sum_integral_adjacent_intervals
    (a := cut n k) (fun _ _ => c.intervalIntegrable _ _), first, last, h.resolve_right size, zero_div]

def upper (n : ℕ) (s : ℝ) (i : ℕ) := 1 + tilt (√2) + s*slab n 0 i
def lower (n : ℕ) (s : ℝ) (i : ℕ) := 1 - tilt (√2) + s*slab n 2 i

/-- Even at the bed the base weight exceeds the largest possible
magnitude of the perturbation. Averaging over a slab respects the bound. -/
theorem positive (n i : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    0 < upper n s i ∧ 0 < lower n s i := by
  have bound (z : ℝ) : ‖DepthProbe.profile (1/32) 0 z‖ ≤ 1/2 := by
    rw [Real.norm_eq_abs, abs_le]
    norm_num [DepthProbe.profile]
    constructor <;> linarith [cos_le_one (7*z), neg_one_le_cos (7*z),
      cos_le_one (9*z), neg_one_le_cos (9*z)]
  have small (k : ℕ) : |slab n k i| ≤ 1/2 := by
    unfold slab Stress.average
    rw [abs_div]
    by_cases h : cut n k (i+1) - cut n k i = 0
    · norm_num [h]
    rw [div_le_iff₀ (abs_pos.mpr h)]
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => bound x)
  have lo (k : ℕ) : -(1/2) ≤ s*slab n k i := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact (mul_le_mul hs (small k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have r : √2 < 3/2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have l : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  unfold upper lower tilt
  constructor <;> linarith [lo 0, lo 2]

/-- One component of the impulse per unit mass. Taking the horizontal
component u = x*vᵧ - y*vₓ gives the angular impulse about the axle. -/
def impulse (n : ℕ) (s u : ℝ) :=
  u * ((mean n (upper n s) + mean n (lower n s))/2)

def contact (n : ℕ) (s u : ℝ) :=
  let a := u * mean n (upper n s)
  let b := u * mean n (lower n s)
  contactBlend (tilt (√2)) ((a+b)/2) ((a-b)/2)

def work (n : ℕ) (s u v : ℝ) :=
  (u^2 + v^2)/2 * ((mean n (fun i => upper n s i ^ 2) + mean n (fun i => lower n s i ^ 2))/2)

/-- The sign changes neither the initial contact nor the impulse, even
compared to the base kick. The two signs also cost equal work from rest. -/
theorem matched {n : ℕ} (hn : 0 < n) (s u v : ℝ) :
    impulse n s u = u ∧ contact n s u = u*(1 + tilt (√2)^2) ∧
    work n (-s) u v = work n s u v := by
  have a := balanced hn (zero_sum hn 0) (1 + tilt (√2))
  have b := balanced hn (zero_sum hn 2) (1 - tilt (√2))
  unfold impulse contact work upper lower contactBlend
  simp only [(a s).1, (b s).1, (a s).2, (b s).2, (a (-s)).2, (b (-s)).2, neg_sq, and_true]
  constructor <;> ring

open DepthProbe

/-- In an isolated column with linear damping the common part of the
profile cancels. This is the half contact gap (minus sign first) for
unit horizontal velocity, before any horizontal transport or refit. -/
theorem isolated (f : ℝ → ℝ) (t : ℝ)
    (top : IntervalIntegrable f MeasureTheory.volume 0 (π/4))
    (bottom : IntervalIntegrable f MeasureTheory.volume (π/4) (π/2)) :
    hoop (fun z => f z + profile (-(1/32)) t z) - hoop (fun z => f z + profile (1/32) t z) =
      (1 + tilt (√2)^2) * (exp (-49*t) - exp (-81*t)) / (8*π) := by
  have add (q : ℝ) : hoop (fun z => f z + profile q t z) = hoop f + hoop (profile q t) := by
    have h : Continuous (profile q t) := by unfold profile; fun_prop
    unfold hoop Stress.average contactBlend
    rw [intervalIntegral.integral_add top (h.intervalIntegrable _ _),
      intervalIntegral.integral_add bottom (h.intervalIntegrable _ _)]
    ring
  rw [add, add, hoop_eq, hoop_eq, readout, readout]
  ring

end
end Water.Pushes
