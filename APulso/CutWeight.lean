import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A rational weight for testing all the rows against the same
remaining duration. The slope uses remaining time, so the derivative
with respect to the date is its negative. -/

namespace APulso.CutFlow
noncomputable section

def watch (a h τ : ℝ) : ℝ := a * τ * h / ((h + τ) * (1 + a * (h + τ)))

def watchSlope (a h τ : ℝ) : ℝ :=
  let z := h + τ
  let u := a * z / (1 + a * z)
  h / z^2 * (h / z * u - τ / z * u^2)

variable {a h τ T t : ℝ}

theorem watch_deriv (ha : 0 ≤ a) (hh : 0 < h) (ht : h ≤ T - t) :
    HasDerivAt (fun s => watch a h (T - s)) (-watchSlope a h (T - t)) t := by
  have z : 0 < h + (T - t) := add_pos hh (hh.trans_le ht)
  have w : 0 < 1 + a * (h + (T - t)) := by positivity
  have d := (hasDerivAt_id' t).const_sub T
  have e := d.const_add h
  apply (((d.const_mul a).mul_const h).div
    (e.mul ((e.const_mul a).const_add 1)) (mul_pos z w).ne').congr_deriv
  unfold watchSlope
  dsimp only [Pi.mul_apply]
  field_simp
  ring

theorem watch_nonneg (ha : 0 ≤ a) (hh : 0 < h) (ht : h ≤ τ) :
    0 ≤ watch a h τ := by
  have tp := hh.trans_le ht
  unfold watch
  positivity

theorem watch_le (ha : 0 ≤ a) (hh : 0 < h) (ht : h ≤ τ) :
    watch a h τ ≤ h / τ := by
  have tp := hh.trans_le ht
  have z : 0 < h + τ := by positivity
  have w : 0 < 1 + a * (h + τ) := by positivity
  rw [watch, div_le_div_iff₀ (mul_pos z w) tp]
  nlinarith only [mul_nonneg (mul_nonneg ha hh.le)
    (show 0 ≤ (h + τ)^2 - τ^2 by nlinarith), mul_nonneg hh.le z.le]

private theorem unit_bounds (ha : 0 ≤ a) {z : ℝ} (hz : 0 < z) :
    a * z / (1 + a * z) ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem watchSlope_abs (ha : 0 ≤ a) (hh : 0 < h) (ht : h ≤ τ) :
    |watchSlope a h τ| ≤ 2 * h / τ^2 := by
  have tp := hh.trans_le ht
  let z := h + τ
  have zp : 0 < z := add_pos hh tp
  let u := a * z / (1 + a * z)
  obtain ⟨u0,u1⟩ : 0 ≤ u ∧ u ≤ 1 := unit_bounds ha zp
  have p := (div_le_one zp).mpr (show h ≤ z from le_add_of_nonneg_right tp.le)
  have q := (div_le_one zp).mpr (show τ ≤ z from le_add_of_nonneg_left hh.le)
  have sm : |h / z * u - τ / z * u^2| ≤ 1 := by
    have x := mul_le_one₀ p u0 u1
    have y := mul_le_one₀ q (sq_nonneg u) (pow_le_one₀ u0 u1 (n := 2))
    exact abs_le.mpr ⟨by linarith only [y, show 0 ≤ h / z * u by positivity],
      by linarith only [x, show 0 ≤ τ / z * u^2 by positivity]⟩
  change |h / z^2 * (h / z * u - τ / z * u^2)| ≤ _
  rw [abs_mul, abs_of_pos (by positivity : 0 < h / z^2)]
  refine (mul_le_of_le_one_right (by positivity) sm).trans ?_
  exact div_le_div₀ (by positivity) (by linarith) (by positivity)
    ((sq_le_sq₀ tp.le zp.le).mpr (le_add_of_nonneg_left hh.le))

theorem watch_identity (ha : 0 ≤ a) (hh : 0 < h) (ht : h ≤ τ) :
    a * watch a h τ + watchSlope a h τ =
      let z := h + τ
      let u := a * z / (1 + a * z)
      a * (h / z) * (τ / z * u^2 + h / z * (1 - u)) := by
  have z := add_pos hh (hh.trans_le ht)
  have w : 0 < 1 + a * (h + τ) := by positivity
  unfold watch watchSlope
  dsimp only
  field_simp
  ring

theorem watch_paid (ha : 0 ≤ a) (hh : 0 < h) (ht : h ≤ τ) :
    0 ≤ a * watch a h τ + watchSlope a h τ := by
  have tp := hh.trans_le ht
  have n := sub_nonneg.mpr (unit_bounds ha (add_pos hh tp)).2
  rw [watch_identity ha hh ht]
  dsimp only
  positivity

theorem watch_lower (ha : 0 ≤ a) (hh : 0 < h) (ht : h ≤ τ) (ht' : τ ≤ 2*h) :
    a / 24 ≤ a * watch a h τ + watchSlope a h τ := by
  let z := h + τ
  have zp : 0 < z := add_pos hh (hh.trans_le ht)
  let u := a * z / (1 + a * z)
  have u1 : u ≤ 1 := (unit_bounds ha zp).2
  have p : 1/3 ≤ h / z := by
    rw [le_div_iff₀ zp]
    unfold z
    linarith
  have q := p.trans (div_le_div_of_nonneg_right ht zp.le)
  have b : 1/4 ≤ τ / z * u^2 + h / z * (1 - u) := by
    linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg u),
      mul_le_mul_of_nonneg_right p (sub_nonneg.mpr u1), sq_nonneg (u - 1/2)]
  rw [watch_identity ha hh ht]
  exact le_trans (show a/24 ≤ a * (1/3) * (1/4) by linarith)
    (mul_le_mul (mul_le_mul_of_nonneg_left p ha) b (by norm_num) (by positivity))

end
end APulso.CutFlow
