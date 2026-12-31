import Mathlib.Analysis.Normed.Group.Tannery

/-! The exact remainder in the ℓ¹ splitting of §4.5. At each index,
the two entries overlap only when they have the same sign. -/

namespace APulso.SignedOverlap
open Filter
open scoped Topology
noncomputable section

def term (x y : ℝ) : ℝ :=
  min (max x 0) (max y 0) + min (max (-x) 0) (max (-y) 0)

theorem term_comm (x y : ℝ) : term x y = term y x := by
  unfold term
  rw [min_comm (max x 0), min_comm (max (-x) 0)]

theorem term_nonneg (x y : ℝ) : 0 ≤ term x y :=
  add_nonneg (le_min (le_max_right ..) (le_max_right ..))
    (le_min (le_max_right ..) (le_max_right ..))

theorem term_le_abs (x y : ℝ) : term x y ≤ |x| :=
  (add_le_add (min_le_left ..) (min_le_left ..)).trans_eq (posPart_add_negPart x)

/-- The extra gain when we split `-x` into `y - x` and `-y`. -/
theorem gain_eq (x y : ℝ) :
    max (y - x) 0 + max (-y) 0 - max (-x) 0 = |y| - term x y := by
  have ay : max y 0 + max (-y) 0 = |y| := posPart_add_negPart y
  unfold term
  cases le_total x y with
  | inl h =>
    rw [max_eq_left (sub_nonneg.mpr h), min_eq_left (max_le_max_right 0 h),
      min_eq_right (max_le_max_right 0 (neg_le_neg h))]
    have hx : max x 0 - max (-x) 0 = x := posPart_sub_negPart x
    have hy : max y 0 - max (-y) 0 = y := posPart_sub_negPart y
    linarith only [ay, hx, hy]
  | inr h =>
    rw [max_eq_right (sub_nonpos.mpr h), min_eq_right (max_le_max_right 0 h),
      min_eq_left (max_le_max_right 0 (neg_le_neg h))]
    linarith only [ay]

theorem abs_sub_eq (x y : ℝ) : |x - y| = |x| + |y| - 2 * term x y := by
  have parts : max (x - y) 0 + max (-(x - y)) 0 = |x - y| := posPart_add_negPart _
  rw [neg_sub] at parts
  have reverse := gain_eq y x
  rw [term_comm y] at reverse
  linarith only [parts, reverse, gain_eq x y]

/-- After removing both same-sign overlaps, what remains of the
negative part is the change in the positive part of the old list. -/
theorem neg_part_sub_term (x y : ℝ) :
    max (-y) 0 - term x y = max (x - y) 0 - max x 0 := by
  have h := gain_eq (-x) (-y)
  have flip : term (-x) (-y) = term x y := by simp only [term, neg_neg, add_comm]
  rw [neg_sub_neg, neg_neg, neg_neg, abs_neg, flip] at h
  have parts : max y 0 + max (-y) 0 = |y| := posPart_add_negPart _
  linarith only [h, parts]

variable {ι : Type*} {a b : ι → ℝ}

/-- The total overlap Ω. The first list alone bounds the sum. -/
def overlap (a b : ι → ℝ) : ℝ := ∑' i, term (a i) (b i)

theorem hasSum_overlap (ha : Summable a) (b : ι → ℝ) :
    HasSum (fun i => term (a i) (b i)) (overlap a b) :=
  (Summable.of_nonneg_of_le (fun _ => term_nonneg ..) (fun _ => term_le_abs ..) ha.abs).hasSum

private theorem summable_min (ha : Summable a) (b : ι → ℝ) :
    Summable (fun i => min (max (a i) 0) (max (b i) 0)) :=
  Summable.of_nonneg_of_le (fun _ => le_min (le_max_right ..) (le_max_right ..))
    (fun _ => (min_le_left ..).trans (max_le (le_abs_self _) (abs_nonneg _))) ha.abs

theorem overlap_eq (ha : Summable a) (b : ι → ℝ) :
    overlap a b = (∑' i, min (max (a i) 0) (max (b i) 0)) +
      ∑' i, min (max (-a i) 0) (max (-b i) 0) :=
  (summable_min ha b).tsum_add (summable_min ha.neg (fun i => -b i))

/-- Subtract twice the common length to obtain the exact ℓ¹ distance. -/
theorem hasSum_abs_sub (ha : Summable a) (hb : Summable b) :
    HasSum (fun i => |a i - b i|) ((∑' i, |a i|) + (∑' i, |b i|) - 2 * overlap a b) :=
  ((ha.abs.hasSum.add hb.abs.hasSum).sub ((hasSum_overlap ha b).mul_left 2)).congr_fun
    (fun _ => abs_sub_eq ..)

theorem tsum_abs_sub_eq (ha : Summable a) (hb : Summable b) :
    (∑' i, |a i - b i|) = (∑' i, |a i|) + (∑' i, |b i|) - 2 * overlap a b :=
  (hasSum_abs_sub ha hb).tsum_eq

private theorem summable_pos (ha : Summable a) : Summable (fun i => max (a i) 0) :=
  Summable.of_nonneg_of_le (fun _ => le_max_right ..)
    (fun _ => max_le (le_abs_self _) (abs_nonneg _)) ha.abs

/-- The signed terms cancel in the difference of the three positive-part sums. -/
theorem tsum_gain_eq (ha : Summable a) (hb : Summable b) :
    (∑' i, max (b i - a i) 0) + (∑' i, max (-b i) 0) - (∑' i, max (-a i) 0) =
      (∑' i, |b i|) - overlap a b := by
  have parts := ((summable_pos (hb.sub ha)).hasSum.add (summable_pos hb.neg).hasSum).sub
    (summable_pos ha.neg).hasSum
  exact parts.unique ((hb.abs.hasSum.sub (hasSum_overlap ha b)).congr_fun fun _ => gain_eq ..)

/-- Pointwise decay suffices. The moving list need not have a summable bound. -/
theorem tendsto_overlap_zero {α : Type*} {l : Filter α} {b : α → ι → ℝ}
    (ha : Summable a) (hb : ∀ i, Tendsto (fun t => b t i) l (𝓝 0)) :
    Tendsto (fun t => overlap a (b t)) l (𝓝 0) := by
  have row (i : ι) : Tendsto (fun t => term (a i) (b t i)) l (𝓝 0) := by
    have lim := (hb i).abs
    rw [abs_zero] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => term_nonneg ..) (fun t => (term_comm _ _).trans_le (term_le_abs _ _))
  have lim := tendsto_tsum_of_dominated_convergence
    (f := fun t i => term (a i) (b t i)) (g := fun _ => 0) ha.abs row
    (Eventually.of_forall fun _ _ => by
      rw [Real.norm_of_nonneg (term_nonneg ..)]
      exact term_le_abs ..)
  simpa only [overlap, tsum_zero] using lim

end
end APulso.SignedOverlap
