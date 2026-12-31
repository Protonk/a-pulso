import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Termwise differentiation on the closed slab. The difference quotient
of each remainder is bounded by twice the uniform derivative bound, even
at a face where the only available increments point into the slab. -/

namespace APulso
open Set Filter
open scoped Topology

variable {D E ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem closed_hasFDeriv_tsum {S : Set D} (hs : Convex ℝ S)
    {b : ι → ℝ} {f : ι → D → E} {g : ι → D → D →L[ℝ] E}
    (hb : Summable b) (d : ∀ i, ∀ x ∈ S, HasFDerivWithinAt (f i) (g i x) S x)
    (bd : ∀ i, ∀ x ∈ S, ‖g i x‖ ≤ b i)
    (sf : ∀ x ∈ S, Summable (fun i => f i x)) {x : D} (hx : x ∈ S) :
    HasFDerivWithinAt (fun y => ∑' i, f i y) (∑' i, g i x) S x := by
  let R (y : D) (i : ι) := f i y - f i x - g i x (y-x)
  have rem (y : D) (hy : y ∈ S) (i : ι) :
      ‖R y i‖ ≤ (b i + b i) * ‖y-x‖ := by
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add
      (hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (d i) (bd i) hx hy)
      (((g i x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bd i x hx) (norm_nonneg _))))
  have lim := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[S] x)
    (f := fun y i => ‖y-x‖⁻¹ * ‖R y i‖) (g := fun _ => (0 : ℝ)) (hb.add hb)
    (fun i => hasFDerivWithinAt_iff_tendsto.mp (d i x hx)) (by
      filter_upwards [self_mem_nhdsWithin] with y hy i
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases h : y = x
      · have pos := (norm_nonneg _).trans (bd i x hx)
        simpa [h] using add_nonneg pos pos
      rw [inv_mul_le_iff₀ (norm_sub_pos_iff.mpr h), mul_comm]
      exact rem y hy i)
  rw [tsum_zero] at lim
  apply hasFDerivWithinAt_iff_tendsto.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have sg : Summable (fun i => g i x) := .of_norm_bounded hb (fun i => bd i x hx)
  let ev := ContinuousLinearMap.apply ℝ E (y-x)
  have eval : (∑' i, g i x) (y-x) = ∑' i, ev (g i x) := ev.map_tsum sg
  have eq : (∑' i, f i y) - (∑' i, f i x) - (∑' i, g i x) (y-x) = ∑' i, R y i := by
    rw [eval, ← (sf y hy).tsum_sub (sf x hx),
      ← ((sf y hy).sub (sf x hx)).tsum_sub (sg.hasSum.mapL ev).summable]
    rfl
  rw [eq, tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact norm_tsum_le_tsum_norm
    (.of_nonneg_of_le (fun i => norm_nonneg _) (rem y hy) ((hb.add hb).mul_right _))

theorem closed_hasDeriv_tsum {s H : ℝ} {b : ι → ℝ} {f g : ι → ℝ → E}
    (hb : Summable b) (d : ∀ i, ∀ t ∈ Icc s H, HasDerivWithinAt (f i) (g i t) (Icc s H) t)
    (bd : ∀ i, ∀ t ∈ Icc s H, ‖g i t‖ ≤ b i)
    (sf : ∀ t ∈ Icc s H, Summable (fun i => f i t)) {t : ℝ} (ht : t ∈ Icc s H) :
    HasDerivWithinAt (fun r => ∑' i, f i r) (∑' i, g i t) (Icc s H) t := by
  let L (i : ι) (r : ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (g i r)
  have le (i) (x) (hx : x ∈ Icc s H) : ‖L i x‖ ≤ b i := by
    unfold L
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact bd i x hx
  have a := closed_hasFDeriv_tsum (convex_Icc s H) hb
    (fun i r hr => (d i r hr).hasFDerivWithinAt) le sf ht
  apply a.hasDerivWithinAt.congr_deriv
  have sm : Summable (fun i => L i t) := .of_norm_bounded hb (fun i => le i t ht)
  exact ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).map_tsum sm).trans
    (tsum_congr fun i => one_smul ℝ (g i t))

end APulso
