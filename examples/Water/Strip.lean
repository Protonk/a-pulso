import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed horizontal frequency in the linear strip

A state contains its surface coefficient and a finite family of vertical
velocity coefficients. In a strip of resting depth `H`, use `A cos(k x)`
for the elevation, `sin(k x) ∑ Uⱼ cos(jπz/(2H))` for the horizontal
velocity, and positive odd labels `j`. Then `bⱼ = 2 sin(jπ/2)/(jπ)`
is the depth average of the vertical basis function. The pressure
coefficient is twice this average. Its decay rate is `dⱼ = r j²`.

The finite system below permits arbitrary real weights and uses a
single exponential for pressure, motion of the surface and mixing.
-/

namespace Water.Strip
open Set Finset
noncomputable section

abbrev State (ι : Type*) := ℝ × (ι → ℝ)

variable {ι : Type*} [Fintype ι]

/-- Energy per horizontal frequency with the same normalization for both terms. -/
def energy (H g : ℝ) (v : State ι) : ℝ :=
  g * v.1 ^ 2 / 2 + H * (∑ i, v.2 i ^ 2) / 4

/-- The generator uses moment weights `b` and vertical decay rates `d`. -/
def generator (H g k : ℝ) (b d : ι → ℝ) : State ι →L[ℝ] State ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (-H * k * ∑ i, b i * v.2 i,
      fun i => 2 * g * k * b i * v.1 - d i * v.2 i)
    map_add' := by
      intro v w
      ext i
      · simp [mul_add, sum_add_distrib]
      · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
        ring
    map_smul' := by
      intro c v
      ext i
      · change -H * k * ∑ j, b j * (c * v.2 j) = c * (-H * k * ∑ j, b j * v.2 j)
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      · change 2*g*k*b i * (c*v.1) - d i * (c*v.2 i) =
          c * (2*g*k*b i * v.1 - d i * v.2 i)
        ring
  }

theorem generator_apply (H g k : ℝ) (b d : ι → ℝ) (v : State ι) :
    generator H g k b d v = (-H * k * ∑ i, b i * v.2 i,
      fun i => 2 * g * k * b i * v.1 - d i * v.2 i) := rfl

/-- The exact finite evolution with the entire retained velocity at launch. -/
def flow (H g k : ℝ) (b d : ι → ℝ) (t : ℝ) (v : State ι) : State ι :=
  (NormedSpace.exp (t • generator H g k b d)) v

@[simp] theorem flow_zero (H g k : ℝ) (b d : ι → ℝ) (v : State ι) :
    flow H g k b d 0 v = v := by simp [flow]

theorem flow_add (H g k : ℝ) (b d : ι → ℝ) (s t : ℝ) (v : State ι) :
    flow H g k b d (s + t) v = flow H g k b d t (flow H g k b d s v) := by
  let +nondep : NormedAlgebra ℚ (State ι →L[ℝ] State ι) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  rw [add_comm s, flow, add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl _).smul_left t).smul_right s)]
  rfl

theorem flow_deriv (H g k : ℝ) (b d : ι → ℝ) (t : ℝ) (v : State ι) :
    HasDerivAt (fun s => flow H g k b d s v)
      (generator H g k b d (flow H g k b d t v)) t := by
  have h := (hasDerivAt_exp_smul_const' (generator H g k b d) t).clm_apply
    (hasDerivAt_const t v)
  rw [map_zero, add_zero] at h
  exact h

variable {H g k t T : ℝ} {b d : ι → ℝ} {X Y : ℝ → State ι}

/-- Read a derivative of the elevation and all the retained velocity rows. -/
theorem rows {v : State ι} (h : HasDerivAt X v t) :
    HasDerivAt (fun s => (X s).1) v.1 t ∧
      ∀ i, HasDerivAt (fun s => (X s).2 i) (v.2 i) t := by
  constructor
  · exact (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h
  · exact hasDerivAt_pi.mp
      ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h)

/-- The rate of energy change from a residual in any coordinate and from
vertical dissipation. The two pressure terms cancel. -/
def energyRate (H g : ℝ) (d : ι → ℝ) (v F : State ι) : ℝ :=
  g * v.1 * F.1 + H / 2 * ∑ i, (v.2 i * F.2 i - d i * v.2 i ^ 2)

theorem residual_energy_deriv {F : State ι}
    (h : HasDerivAt X (generator H g k b d (X t) + F) t) :
    HasDerivAt (fun s => energy H g (X s))
      (energyRate H g d (X t) F) t := by
  obtain ⟨ha, hu⟩ := rows h
  simp only [generator_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply] at ha hu
  have ea := ((ha.fun_pow 2).const_mul g).div_const 2
  have eu := ((HasDerivAt.fun_sum (u := univ) fun i _ =>
    (hu i).fun_pow 2).const_mul H).div_const 4
  apply (ea.fun_add eu).congr_deriv
  have split (a w r : ℝ) : g * ((↑(2 : ℕ) : ℝ) * a ^ (2 - 1 : ℕ) * (w + r)) / 2 =
      g * a * r + g * a * w := by ring
  rw [split, add_assoc, energyRate]
  congr 1
  simp only [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Acceleration applied to the velocity rows only. -/
theorem forced_energy_deriv {F : ι → ℝ}
    (h : HasDerivAt X (generator H g k b d (X t) + (0,F)) t) :
    HasDerivAt (fun s => energy H g (X s))
      (H / 2 * ∑ i, ((X t).2 i * F i - d i * (X t).2 i ^ 2)) t := by
  simpa only [energyRate, mul_zero, zero_add] using residual_energy_deriv h

theorem energy_deriv (h : HasDerivAt X (generator H g k b d (X t)) t) :
    HasDerivAt (fun s => energy H g (X s))
      (-(H / 2) * ∑ i, d i * (X t).2 i ^ 2) t := by
  have eq : HasDerivAt X (generator H g k b d (X t) + (0, (0 : ι → ℝ))) t := by
    rw [show ((0, (0 : ι → ℝ)) : State ι) = 0 from rfl, add_zero]
    exact h
  simpa only [Pi.zero_apply, mul_zero, zero_sub, sum_neg_distrib,
    mul_neg, neg_mul] using forced_energy_deriv eq

/-- A common derivative ceiling on a closed segment gives an endpoint estimate. -/
private theorem growth {f f' : ℝ → ℝ} {a C : ℝ} (ha : a ≤ T)
    (df : ∀ s ∈ Icc a T, HasDerivAt f (f' s) s)
    (cap : ∀ s ∈ Icc a T, f' s ≤ C) :
    f T - f a ≤ C * (T - a) := by
  apply (convex_Icc a T).image_sub_le_mul_sub_of_deriv_le
    (fun s hs => (df s hs).continuousAt.continuousWithinAt)
    (fun s hs => (df s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    _ a ⟨le_rfl, ha⟩ T ⟨ha, le_rfl⟩ ha
  intro s hs
  rw [(df s (interior_subset hs)).deriv]
  exact cap s (interior_subset hs)

theorem energy_nonincrease {a : ℝ} (hH : 0 ≤ H) (hd : ∀ i, 0 ≤ d i) (ht : a ≤ T)
    (h : ∀ s ∈ Icc a T, HasDerivAt X (generator H g k b d (X s)) s) :
    energy H g (X T) ≤ energy H g (X a) := by
  have drop := growth (C := 0) ht (fun s hs => energy_deriv (h s hs)) fun s _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _))
  rwa [zero_mul, sub_nonpos] at drop

theorem energy_le (hH : 0 ≤ H) (hd : ∀ i, 0 ≤ d i) (ht : 0 ≤ t) (v : State ι) :
    energy H g (flow H g k b d t v) ≤ energy H g v := by
  simpa only [flow_zero] using
    energy_nonincrease hH hd ht fun s _ => flow_deriv H g k b d s v

theorem elevation_le (hH : 0 ≤ H) (g : ℝ) (v : State ι) :
    g * v.1 ^ 2 / 2 ≤ energy H g v := by
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg hH (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num))

theorem eq_zero (hH : 0 < H) (hg : 0 < g) {v : State ι} (h : energy H g v ≤ 0) :
    v = 0 := by
  have a : v.1 = 0 := by
    by_contra ha
    exact (not_lt.mpr ((elevation_le hH.le g v).trans h))
      (div_pos (mul_pos hg (sq_pos_of_ne_zero ha)) (by norm_num))
  refine Prod.ext a (funext fun i => ?_)
  change v.2 i = 0
  by_contra hi
  have hi' : 0 < ∑ j, v.2 j ^ 2 := (sq_pos_of_ne_zero hi).trans_le
    (single_le_sum (f := fun j => v.2 j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
  exact (not_lt.mpr h) (add_pos_of_nonneg_of_pos (by positivity)
    (div_pos (mul_pos hH hi') (by norm_num)))

/-- Equality at one date determines all retained coefficients at any later date
on which both paths obey the same finite equations. -/
theorem unique {a : ℝ} (hH : 0 < H) (hg : 0 < g) (hd : ∀ i, 0 ≤ d i) (ht : a ≤ T)
    (hx : ∀ s ∈ Icc a T, HasDerivAt X (generator H g k b d (X s)) s)
    (hy : ∀ s ∈ Icc a T, HasDerivAt Y (generator H g k b d (Y s)) s)
    (same : X a = Y a) : X T = Y T := by
  apply sub_eq_zero.mp
  apply eq_zero hH hg
  have diff (s) (hs : s ∈ Icc a T) : HasDerivAt (fun r => X r - Y r)
      (generator H g k b d (X s - Y s)) s := by
    rw [map_sub]
    exact (hx s hs).fun_sub (hy s hs)
  have h := energy_nonincrease hH.le hd ht diff
  rw [same, sub_self] at h
  simpa [energy] using h

/-- A single horizontal cosine stays strictly wet under the small-energy condition. -/
theorem positive_depth (hH : 0 < H) (hg : 0 < g) (hd : ∀ i, 0 ≤ d i) (ht : 0 ≤ t)
    {v : State ι} (small : energy H g v < g * H ^ 2 / 2) (x : ℝ) :
    0 < H + (flow H g k b d t v).1 * Real.cos (k * x) := by
  let w := flow H g k b d t v
  have below : g * w.1 ^ 2 / 2 < g * H ^ 2 / 2 :=
    (elevation_le hH.le g w).trans_lt ((energy_le hH.le hd ht v).trans_lt small)
  have bound := abs_lt_of_sq_lt_sq
    ((mul_lt_mul_iff_right₀ hg).mp ((div_lt_div_iff_of_pos_right (by norm_num)).mp below)) hH.le
  have h : |w.1 * Real.cos (k * x)| < H := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) bound
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp (abs_lt.mp h).1

/-- An omitted row with zero initial velocity stays zero. -/
theorem omitted_row (H g k : ℝ) {i : ι} (hd : 0 ≤ d i) (ht : 0 ≤ t)
    {v : State ι} (hb : b i = 0) (hv : v.2 i = 0) :
    (flow H g k b d t v).2 i = 0 := by
  let u (s : ℝ) := (flow H g k b d s v).2 i
  have du (s : ℝ) : HasDerivAt u (-(d i) * u s) s := by
    have h := (rows (flow_deriv H g k b d s v)).2 i
    simpa only [generator_apply, hb, mul_zero, zero_mul, zero_sub, neg_mul] using h
  have ds (s : ℝ) : HasDerivAt (fun r => u r ^ 2) (-2 * d i * u s ^ 2) s := by
    apply ((du s).fun_pow 2).congr_deriv
    ring
  have e := growth (C := 0) ht (fun s _ => ds s) fun s _ =>
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hd) (sq_nonneg _)
  have zero : u 0 = 0 := by simp [u, hv]
  rw [zero, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_mul] at e
  exact sq_eq_zero_iff.mp (e.antisymm (sq_nonneg _))

private theorem work_le (u f : ℝ) {r : ℝ} (hr : 0 < r) :
    u * f - r * u ^ 2 ≤ f ^ 2 / r / 4 := by
  field_simp
  nlinarith only [sq_nonneg (f - 2*r*u)]

/-- Pay for acceleration errors with the dissipation of the rows they affect.
The bound uses the inverse decay rates, so it can be small for a long tail. -/
theorem forced_energy_le (hH : 0 ≤ H) (hd : ∀ i, 0 < d i) (ht : 0 ≤ t)
    {F : ℝ → ι → ℝ} {M : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt X (generator H g k b d (X s) + (0,F s)) s)
    (cap : ∀ s ∈ Icc (0 : ℝ) t, (∑ i, F s i ^ 2 / d i) ≤ M) :
    energy H g (X t) ≤ energy H g (X 0) + t * H * M / 8 := by
  have bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      H / 2 * (∑ i, ((X s).2 i * F s i - d i * (X s).2 i ^ 2)) ≤ H / 2 * (M / 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ i, (F s i ^ 2 / d i / 4) := sum_le_sum fun i _ => work_le _ _ (hd i)
      _ = (∑ i, F s i ^ 2 / d i) / 4 := by simp only [div_eq_mul_inv, sum_mul]
      _ ≤ _ := div_le_div_of_nonneg_right (cap s hs) (by norm_num)
  have h' := growth ht (fun s hs => forced_energy_deriv (h s hs)) bound
  linarith

/-- Compare a larger system to a smaller one on the same index set.
Retained entries have the same weights. Pad every dropped row of the
smaller system by zero weight and zero initial velocity. -/
theorem truncation (hH : 0 ≤ H) (hg : 0 ≤ g) (hd : ∀ i, 0 < d i) (ht : 0 ≤ t)
    (k : ℝ) (v w : State ι) {a : ι → ℝ}
    (keep : ∀ i, a i = b i ∨ a i = 0 ∧ w.2 i = 0) :
    energy H g (flow H g k b d t v - flow H g k a d t w) ≤
      energy H g (v - w) +
        t * H * g * k ^ 2 * energy H g w * ∑ i, (b i - a i) ^ 2 / d i := by
  let U (s : ℝ) := flow H g k b d s v
  let V (s : ℝ) := flow H g k a d s w
  let F (s : ℝ) (i : ι) := 2 * g * k * (b i - a i) * (V s).1
  have diff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      HasDerivAt (fun r => U r - V r)
        (generator H g k b d (U s - V s) + (0,F s)) s := by
    apply ((flow_deriv H g k b d s v).fun_sub (flow_deriv H g k a d s w)).congr_deriv
    change generator H g k b d (U s) - generator H g k a d (V s) = _
    rw [map_sub]
    have balance : (∑ i, a i * (V s).2 i) = ∑ i, b i * (V s).2 i := by
      refine sum_congr rfl fun i _ => ?_
      rcases keep i with same | ⟨zero, start⟩
      · rw [same]
      · have vel : (V s).2 i = 0 := omitted_row H g k (hd i).le hs.1 zero start
        rw [vel, mul_zero, mul_zero]
    ext i
    · simp only [generator_apply, Prod.fst_sub, Prod.fst_add, balance, add_zero]
    · simp only [generator_apply, Prod.snd_sub, Prod.snd_add, Pi.sub_apply,
        Pi.add_apply, F]
      ring
  let tail := ∑ i, (b i - a i) ^ 2 / d i
  have bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      (∑ i, F s i ^ 2 / d i) ≤ 8 * g * k ^ 2 * energy H g w * tail := by
    have nonneg : 0 ≤ tail := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hd i).le
    have height : g * (V s).1 ^ 2 / 2 ≤ energy H g w :=
      (elevation_le hH g (V s)).trans (energy_le hH (fun i => (hd i).le) hs.1 w)
    calc
      _ = 8 * g * k ^ 2 * (g * (V s).1 ^ 2 / 2) * tail := by
        unfold tail
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold F
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left height (by positivity)) nonneg
  have final := forced_energy_le hH hd ht diff bound
  have launch : U 0 - V 0 = v - w := by simp only [U, V, flow_zero]
  rw [launch] at final
  exact final.trans_eq (by unfold tail; ring)

theorem energy_nonneg (hH : 0 ≤ H) (hg : 0 ≤ g) (v : State ι) :
    0 ≤ energy H g v :=
  (div_nonneg (mul_nonneg hg (sq_nonneg _)) (by norm_num)).trans (elevation_le hH g v)

private theorem rate_cap (hH : 0 ≤ H) (hg : 0 ≤ g) (hd : ∀ i, 0 ≤ d i)
    {v F : State ι} {S B : ℝ} (hs : 0 < S) (hb : 0 < B)
    (state : energy H g v ≤ S ^ 2) (force : energy H g F ≤ B ^ 2) :
    energyRate H g d v F ≤ 2 * S * B := by
  apply (mul_le_mul_iff_right₀ (mul_pos hs hb)).mp
  calc
    _ ≤ B ^ 2 * energy H g v + S ^ 2 * energy H g F := by
      unfold energyRate energy
      rw [mul_add, mul_add, mul_add, add_add_add_comm (B ^ 2 * _) (B ^ 2 * _)]
      apply add_le_add
      · nlinarith only [mul_nonneg hg (sq_nonneg (B * v.1 - S * F.1))]
      · simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        have loss := mul_nonneg (mul_nonneg (mul_pos hs hb).le hH)
          (mul_nonneg (hd i) (sq_nonneg (v.2 i)))
        nlinarith only [loss, mul_nonneg hH (sq_nonneg (B * v.2 i - S * F.2 i))]
    _ ≤ B ^ 2 * S ^ 2 + S ^ 2 * B ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left state (sq_nonneg _))
        (mul_le_mul_of_nonneg_left force (sq_nonneg _))
    _ = _ := by ring

/-- Estimate a residual in all rows, including the elevation. This estimate
also permits undamped modes. Smoothing the square root avoids division by
zero when the two paths agree. -/
theorem residual_le (hH : 0 ≤ H) (hg : 0 ≤ g) (hd : ∀ i, 0 ≤ d i) (ht : 0 ≤ t)
    {F : ℝ → State ι} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt X (generator H g k b d (X s) + F s) s)
    (cap : ∀ s ∈ Icc (0 : ℝ) t, energy H g (F s) ≤ B ^ 2) :
    √(energy H g (X t)) ≤ √(energy H g (X 0)) + B * t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (t + 1)
  have hp : 0 < δ := by unfold δ; positivity
  let E (s : ℝ) := energy H g (X s)
  let D (s : ℝ) := √(E s + δ ^ 2)
  have nn (s) : 0 ≤ E s := energy_nonneg hH hg _
  have pos (s) : 0 < E s + δ ^ 2 := add_pos_of_nonneg_of_pos (nn s) (by positivity)
  have deriv (s) (hs : s ∈ Icc (0 : ℝ) t) :
      HasDerivAt D (energyRate H g d (X s) (F s) / (2 * D s)) s :=
    ((residual_energy_deriv (h s hs)).add_const (δ ^ 2)).sqrt (pos s).ne'
  have cap' (s) (hs : s ∈ Icc (0 : ℝ) t) :
      energyRate H g d (X s) (F s) / (2 * D s) ≤ B + δ := by
    have sd : 0 < D s := Real.sqrt_pos.mpr (pos s)
    rw [div_le_iff₀ (by positivity), mul_comm (B + δ)]
    apply rate_cap hH hg hd sd (by positivity)
    · rw [show D s ^ 2 = E s + δ ^ 2 from Real.sq_sqrt (pos s).le]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (cap s hs).trans (pow_le_pow_left₀ hb (le_add_of_nonneg_right hp.le) _)
  have bound := growth ht deriv cap'
  have low : √(E t) ≤ D t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have start : D 0 ≤ √(E 0) + δ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt (nn 0), mul_nonneg (Real.sqrt_nonneg (E 0)) hp.le]
  have budget : δ * (t + 1) = ε := div_mul_cancel₀ _ (by positivity)
  change √(E t) ≤ √(E 0) + B*t + ε
  linarith only [bound, low, start, budget]

/-- The entire residual of an approximate path controls its error relative
to the exact exponential from any prescribed initial state. -/
theorem evaluator_error (hH : 0 ≤ H) (hg : 0 ≤ g) (hd : ∀ i, 0 ≤ d i) (ht : 0 ≤ t)
    {F : ℝ → State ι} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt X (generator H g k b d (X s) + F s) s)
    (cap : ∀ s ∈ Icc (0 : ℝ) t, energy H g (F s) ≤ B ^ 2) (v : State ι) :
    √(energy H g (X t - flow H g k b d t v)) ≤ √(energy H g (X 0 - v)) + B * t := by
  have diff (s) (hs : s ∈ Icc (0 : ℝ) t) :
      HasDerivAt (fun r => X r - flow H g k b d r v)
        (generator H g k b d (X s - flow H g k b d s v) + F s) s := by
    rw [map_sub, sub_add_eq_add_sub]
    exact (h s hs).fun_sub (flow_deriv H g k b d s v)
  simpa only [flow_zero] using residual_le hH hg hd ht hb diff cap

/-- The browser uses the surface and velocity coordinates scaled by
the square roots of their two energy weights. -/
def normalized (H g : ℝ) (v : State ι) : State ι :=
  (√g * v.1, fun i => √(H / 2) * v.2 i)

theorem normalized_energy (hH : 0 ≤ H) (hg : 0 ≤ g) (v : State ι) :
    energy 2 1 (normalized H g v) = energy H g v := by
  simp only [energy, normalized, mul_pow, Real.sq_sqrt hg,
    Real.sq_sqrt (show 0 ≤ H / 2 by positivity), ← mul_sum]
  ring

/-- In the scaled coordinates `generator 2 1 (1/2) c d` sends `(x,y)`
to `(-∑ cᵢ yᵢ, c x - d y)`. -/
theorem normalized_generator (hH : 0 ≤ H) (hg : 0 ≤ g)
    (k : ℝ) (b d : ι → ℝ) (v : State ι) :
    normalized H g (generator H g k b d v) =
      generator 2 1 (1/2) (fun i => √(2*g*H) * k * b i) d (normalized H g v) := by
  have scale : √(2*g*H) = 2 * √g * √(H / 2) := by
    apply (sq_eq_sq₀ (by positivity : 0 ≤ √(2*g*H)) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hg,
      Real.sq_sqrt (by positivity)]
    ring
  simp only [generator_apply, normalized, scale]
  ext i
  · simp only [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have half := Real.sq_sqrt (show 0 ≤ H / 2 by positivity)
    linear_combination 2 * √g * k * b i * v.2 i * half
  · linear_combination -2 * √(H / 2) * k * b i * v.1 * Real.sq_sqrt hg

theorem normalized_flow (hH : 0 ≤ H) (hg : 0 ≤ g) (hd : ∀ i, 0 ≤ d i)
    (ht : 0 ≤ t) (k : ℝ) (b : ι → ℝ) (v : State ι) :
    normalized H g (flow H g k b d t v) =
      flow 2 1 (1/2) (fun i => √(2*g*H) * k * b i) d t (normalized H g v) := by
  let c (i : ι) := √(2*g*H) * k * b i
  let W (s : ℝ) := normalized H g (flow H g k b d s v)
  have dw (s : ℝ) : HasDerivAt W (generator 2 1 (1/2) c d (W s)) s := by
    unfold W c
    rw [← normalized_generator hH hg]
    obtain ⟨ha,hu⟩ := rows (flow_deriv H g k b d s v)
    exact (ha.const_mul (√g)).prodMk
      (hasDerivAt_pi.mpr fun i => (hu i).const_mul (√(H / 2)))
  apply unique (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1)
    hd ht (fun s _ => dw s) (fun s _ => flow_deriv 2 1 (1/2) c d s (normalized H g v))
  simp [W]

end
end Water.Strip
