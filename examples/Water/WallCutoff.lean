import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal cutoffs at a discharging wall

For fixed finite depth data take the real Laplace variable s > 0.
This file studies the two displayed response formulas as functions
of s. It assumes neither a partial fraction expansion nor a converse
from transform limits to a time-domain solution.
-/

namespace Water.WallCutoff
open Real Filter Topology Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

def D (H g : ℝ) (b d : ι → ℝ) (s : ℝ) :=
  2*g*H * ∑ i, b i ^ 2 / (s + d i)

def speed (H g : ℝ) (b : ι → ℝ) := √(2*g*H * ∑ i, b i ^ 2)

def coth (x : ℝ) := cosh x / sinh x

/-- The continuous horizontal response per unit outward flux, with
the minus sign assigned to the elevation change. -/
def full (W : ℝ) (K : ℝ → ℝ) (s : ℝ) :=
  coth (W * √(s / K s)) / √(s * K s)

/-- Keep the constant row and the first M nonconstant cosines. -/
def cutoff (W : ℝ) (K : ℝ → ℝ) (M : ℕ) (s : ℝ) :=
  1/(W*s) + 2/W * ∑ m ∈ range M, 1/(s + K s * (((m:ℝ)+1)*π/W)^2)

variable {H g W s : ℝ} {b d : ι → ℝ}

/-- The same speed squared as in the characteristic derivative. -/
theorem speed_sq (hH : 0 < H) (hg : 0 < g) (b : ι → ℝ) :
    speed H g b ^ 2 = 2*g*H * ∑ i, b i ^ 2 :=
  sq_sqrt (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))

theorem speed_pos (hH : 0 < H) (hg : 0 < g) (hb : ∃ i, b i ≠ 0) :
    0 < speed H g b := by
  obtain ⟨i,hi⟩ := hb
  exact sqrt_pos.mpr (mul_pos (by positivity) (sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩))

theorem D_pos (hH : 0 < H) (hg : 0 < g) (hb : ∃ i, b i ≠ 0)
    (hd : ∀ i, 0 ≤ d i) (hs : 0 < s) : 0 < D H g b d s := by
  obtain ⟨i,hi⟩ := hb
  exact mul_pos (by positivity) (sum_pos'
    (fun j _ => div_nonneg (sq_nonneg _) (add_nonneg hs.le (hd j)))
    ⟨i, mem_univ _, div_pos (sq_pos_of_ne_zero hi) (add_pos_of_pos_of_nonneg hs (hd i))⟩)

theorem D_anti (hH : 0 < H) (hg : 0 < g) (b : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    {t : ℝ} (hs : 0 < s) (hst : s ≤ t) : D H g b d t ≤ D H g b d s :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _)
    (add_pos_of_pos_of_nonneg hs (hd i)) (add_le_add_left hst _)) (by positivity)

/-- Multiplication by s removes the common decay of all finitely many
terms. Each nonzero row contributes to the square of the speed. -/
theorem scaled_D_high (H g : ℝ) (b : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    Tendsto (fun s => s * D H g b d s) atTop (𝓝 (2*g*H * ∑ i, b i ^ 2)) := by
  have term (i) : Tendsto (fun s => s * (b i ^ 2 / (s + d i))) atTop (𝓝 (b i ^ 2)) := by
    have grow : Tendsto (fun s : ℝ => s + d i) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (hd i)) tendsto_id
    have small := (tendsto_const_nhds (x := d i)).div_atTop grow
    have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub small).const_mul (b i ^ 2)
    rw [sub_zero, mul_one] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have h := add_pos_of_pos_of_nonneg hs (hd i)
    field_simp
    ring
  have lim := (tendsto_finsetSum univ (fun i _ => term i)).const_mul (2*g*H)
  simpa only [D, ← mul_sum, mul_left_comm (2*g*H)] using lim

/-- Divide numerator and denominator by exp x. -/
theorem coth_high : Tendsto coth atTop (𝓝 1) := by
  have grow := tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0)
  have small := tendsto_exp_atBot.comp grow
  have one := tendsto_const_nhds (f := (atTop : Filter ℝ)) (x := (1:ℝ))
  have lim := (one.add small).div (one.sub small) (by norm_num)
  rw [add_zero, sub_zero, div_one] at lim
  apply lim.congr
  intro x
  change (1 + exp (-2*x))/(1 - exp (-2*x)) = _
  rw [coth, cosh_eq, sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← mul_div_mul_left _ _ (exp_pos x).ne']
  simp only [mul_add, mul_sub, mul_one, ← exp_add, show x + -2*x = -x by ring]

/-- No horizontal cutoff. The limit is the reciprocal of the
characteristic speed for the given finite depth family. -/
theorem full_high (hW : 0 < W) (hH : 0 < H) (hg : 0 < g) (hb : ∃ i, b i ≠ 0)
    (hd : ∀ i, 0 ≤ d i) :
    Tendsto (full W (D H g b d)) atTop (𝓝 (1 / speed H g b)) := by
  have grow : Tendsto (fun s => s / D H g b d s) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_div_const (D_pos hH hg hb hd zero_lt_one))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    have pos := zero_lt_one.trans_le hs
    exact div_le_div_of_nonneg_left pos.le (D_pos hH hg hb hd pos)
      (D_anti hH hg b hd zero_lt_one hs)
  have num := coth_high.comp ((tendsto_sqrt_atTop.comp grow).const_mul_atTop hW)
  exact num.div (scaled_D_high H g b hd).sqrt (speed_pos hH hg hb).ne'

/-- Each horizontal row contributes at most its weight times 1/s. -/
theorem cutoff_bound {K : ℝ → ℝ} (hW : 0 < W) (hs : 0 < s) (hk : 0 ≤ K s) (M : ℕ) :
    0 ≤ cutoff W K M s ∧ cutoff W K M s ≤ (1 + 2*(M:ℝ)) / (W*s) := by
  constructor
  · unfold cutoff
    apply add_nonneg (by positivity)
    exact mul_nonneg (by positivity) (sum_nonneg fun m _ => by positivity)
  calc
    _ ≤ 1/(W*s) + 2/W * ∑ _m ∈ range M, 1/s := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_le_sum fun m _ => div_le_div_of_nonneg_left zero_le_one hs
          (le_add_of_nonneg_right (mul_nonneg hk (sq_nonneg _)))) (by positivity))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

/-- With the number of horizontal cosines fixed, the high-frequency
limit vanishes even though every depth row is retained. -/
theorem cutoff_high (hW : 0 < W) (hH : 0 < H) (hg : 0 < g) (hb : ∃ i, b i ≠ 0)
    (hd : ∀ i, 0 ≤ d i) (M : ℕ) :
    Tendsto (cutoff W (D H g b d) M) atTop (𝓝 0) := by
  have bd := (eventually_gt_atTop (0:ℝ)).mono fun _ hs =>
    cutoff_bound hW hs (D_pos hH hg hb hd hs).le M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hW))
    (bd.mono fun _ h => h.1) (bd.mono fun _ h => h.2)

/-- Keep only the product x coth x near zero. The derivative of sinh
supplies its limit on the punctured neighborhood. -/
theorem coth_low : Tendsto (fun x => x * coth x) (𝓝[≠] 0) (𝓝 1) := by
  have ds : HasDerivAt sinh 1 0 := by
    have sub := ((Real.hasDerivAt_exp 0).fun_sub ((hasDerivAt_id' (0:ℝ)).fun_neg.exp)).div_const 2
    rw [show sinh = fun x => (exp x - exp (-x))/2 from funext sinh_eq]
    apply sub.congr_deriv
    norm_num
  have ratio := hasDerivAt_iff_tendsto_slope_zero.mp ds
  simp only [zero_add, sinh_zero, sub_zero, smul_eq_mul] at ratio
  have lim := ((continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds).div ratio one_ne_zero
  rw [cosh_zero, div_one] at lim
  apply lim.congr
  intro x
  change cosh x / (x⁻¹ * sinh x) = _
  simp only [coth, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem small_s : ∀ᶠ (s : ℝ) in 𝓝[>] 0, 0 < s ∧ s ≤ 1 :=
  eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le)

private theorem small_ratio (a : ℝ) : Tendsto (fun s => s / a) (𝓝[>] 0) (𝓝 0) := by
  have zero : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_div, id_eq] using zero.div_const a

/-- For unit cumulative discharge the constant row has weight 1/W.
The result still holds with one or more undamped depth modes. -/
theorem full_low (hW : 0 < W) (hH : 0 < H) (hg : 0 < g) (hb : ∃ i, b i ≠ 0)
    (hd : ∀ i, 0 ≤ d i) :
    Tendsto (fun s => W*s * full W (D H g b d) s) (𝓝[>] 0) (𝓝 1) := by
  let K := D H g b d
  have zero : Tendsto (fun s => s / K s) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (small_ratio (K 1)) ?_ ?_
    · exact small_s.mono fun _ h => div_nonneg h.1.le (D_pos hH hg hb hd h.1).le
    · exact small_s.mono fun _ h => div_le_div_of_nonneg_left h.1.le
        (D_pos hH hg hb hd zero_lt_one) (D_anti hH hg b hd h.1 h.2)
  have arg : Tendsto (fun s => W * √(s / K s)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using zero.sqrt.const_mul W, ?_⟩
    exact small_s.mono fun _ h =>
      (mul_pos hW (sqrt_pos.mpr (div_pos h.1 (D_pos hH hg hb hd h.1)))).ne'
  apply (coth_low.comp arg).congr'
  filter_upwards [small_s] with s h
  change W * √(s / K s) * coth (W * √(s / K s)) =
    W*s * (coth (W * √(s / K s)) / √(s * K s))
  have hs := h.1
  have hk : 0 < K s := D_pos hH hg hb hd hs
  rw [sqrt_div hs.le, sqrt_mul hs.le]
  field_simp
  rw [sq_sqrt hs.le, mul_comm]

/-- A fixed horizontal cutoff passes the same low-frequency test as
the full response. The disagreement in the high-frequency test remains. -/
theorem cutoff_low (hW : 0 < W) (hH : 0 < H) (hg : 0 < g) (hb : ∃ i, b i ≠ 0)
    (hd : ∀ i, 0 ≤ d i) (M : ℕ) :
    Tendsto (fun s => W*s * cutoff W (D H g b d) M s) (𝓝[>] 0) (𝓝 1) := by
  let K := D H g b d
  let k (m : ℕ) := ((m:ℝ)+1)*π/W
  have term (m : ℕ) : Tendsto (fun s => s / (s + K s * k m ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have kp : 0 < k m := by unfold k; positivity
    have low := mul_pos (D_pos hH hg hb hd zero_lt_one) (sq_pos_of_pos kp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (small_ratio (K 1 * k m ^ 2)) ?_ ?_
    · exact small_s.mono fun _ h => div_nonneg h.1.le
        (add_nonneg h.1.le (mul_nonneg (D_pos hH hg hb hd h.1).le (sq_nonneg _)))
    exact small_s.mono fun _ h => div_le_div_of_nonneg_left h.1.le low
      ((mul_le_mul_of_nonneg_right (D_anti hH hg b hd h.1 h.2) (sq_nonneg _)).trans
        (le_add_of_nonneg_left h.1.le))
  have lim := ((tendsto_finsetSum (range M) fun m _ => term m).const_mul 2).const_add 1
  rw [sum_const_zero, mul_zero, add_zero] at lim
  apply lim.congr'
  filter_upwards [small_s] with s h
  have hs := h.1
  rw [cutoff, mul_add, mul_one_div_cancel (mul_pos hW hs).ne']
  congr 1
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold k K
  rw [← mul_assoc (W*s), show W*s * (2/W) = 2*s by field_simp]
  ring

end
end Water.WallCutoff
