import APulso.CutLimit
import APulso.CutWindow

/-! Exhaustion by finite transfers between consecutive disjoint sets.
The starting date and the distance multiplier can be chosen in advance. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Brocot Filter MeasureTheory
open scoped Topology Classical
noncomputable section

variable {u g : ℝ → State} {s T r a b : ℝ}
variable {G : Finset Lattice → Finset Lattice}

theorem between_integrable (h : Run u g s T) (hr : r ∈ Set.Ico s T)
    (F H : Finset Lattice) :
    IntervalIntegrable (fun t => between (u t) F H) volume r T := by
  have tail : Run u g r T :=
    ⟨hr.2, h.force.mono (Set.Icc_subset_Icc_left hr.1),
      fun t ht => (h.arc t ⟨hr.1.trans ht.1, ht.2⟩).restrict hr.1 le_rfl⟩
  have A := IntervalIntegrable.sum H (fun q _ => IntervalIntegrable.sum F
    (fun p _ => edge_integrable tail p q))
  convert A using 1 <;> try rfl
  funext t
  simp only [between, Finset.sum_apply]

/-- A single estimate by the omitted part of the price suffices for
both the pointwise and the integrated limit. -/
theorem vanish (h : Run u g s T) (hr : r ∈ Set.Ico s T) (hb : 0 ≤ b)
    (f : State → Finset Lattice → ℝ)
    (I : ∀ F, IntervalIntegrable (fun t => f (u t) F) volume r T)
    (bound : ∀ v F, |f v F| ≤
      b * ((1 + energy v)*slopeSize v - ∑ q ∈ F, price v q)) :
    Tendsto (fun F => ∫ t in r..T, f (u t) F) atTop (𝓝 0) := by
  have point (v : State) : Tendsto (f v) atTop (𝓝 0) := by
    let P := (1 + energy v)*slopeSize v
    have l : Tendsto (fun F : Finset Lattice => ∑ q ∈ F, price v q) atTop (𝓝 P) := total v
    have upper := (l.const_sub P).const_mul b
    rw [sub_self,mul_zero] at upper
    exact squeeze_zero_norm' (Eventually.of_forall fun F => by
      rw [Real.norm_eq_abs]
      exact bound v F) upper
  let M := RelayLate.reserve (u s) g s T
  have err : Tendsto (fun F => ∫ t in r..T, f (u t) F) atTop
      (𝓝 (∫ _t in r..T, (0:ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => b * (1 + M) * slopeSize (u t))
    · exact Eventually.of_forall fun F => (I F).aestronglyMeasurable_restrict_uIoc
    · refine Eventually.of_forall fun F => ?_
      have except : ∀ᵐ t : ℝ ∂volume, t ≠ T := by rw [ae_iff]; simp
      filter_upwards [except] with t ne ht
      rw [Set.uIoc_of_le hr.2.le] at ht
      rw [Real.norm_eq_abs,mul_assoc]
      refine (bound (u t) F).trans (mul_le_mul_of_nonneg_left ?_ hb)
      refine (sub_le_self _ (Finset.sum_nonneg fun q _ => price_nn _ q)).trans ?_
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (h.energy_le ⟨hr.1.trans ht.1.le, ht.2.lt_of_ne ne⟩)) (sq_nonneg _)
    · apply IntervalIntegrable.const_mul
      apply h.slope_integrable.mono_set
      rw [Set.uIcc_of_le hr.2.le,Set.uIcc_of_le h.lt.le]
      exact Set.Icc_subset_Icc_left hr.1
    · exact ae_of_all _ fun t _ => point (u t)
  rw [intervalIntegral.integral_zero] at err
  exact err

theorem finite (h : Run u g s T) (hr : r ∈ Set.Ico s T)
    (hb : 0 ≤ b) (c : ∀ F, Covers b F (G F)) :
    Tendsto (fun F => ∫ t in r..T, between (u t) F (G F)) atTop
      (𝓝 (TerminalMass.gap u g s T)) := by
  have err := vanish h hr hb (fun v F => out v F - between v F (G F))
    (fun F => (integrable h hr F).sub (between_integrable h hr F (G F)))
    (fun v F => miss v hb (c F))
  have limit := (restart h hr).sub err
  rw [sub_zero] at limit
  refine limit.congr' (Eventually.of_forall fun F => ?_)
  simp only [intervalIntegral.integral_sub (integrable h hr F)
    (between_integrable h hr F (G F)), sub_sub_cancel]

def layer (a : ℝ) (F : Finset Lattice) := advance a F \ F

theorem advance_atTop (a : ℝ) : Tendsto (advance a) atTop atTop :=
  tendsto_atTop_mono (fun _ => Finset.subset_union_left) tendsto_id

theorem near (h : Run u g s T) (hr : r ∈ Set.Ico s T) (ha : 0 < a) :
    Tendsto (fun F => ∫ t in r..T, between (u t) F (layer a F)) atTop
      (𝓝 (TerminalMass.gap u g s T)) := by
  refine (finite h hr (by positivity) (covers ha)).congr' (Eventually.of_forall fun F => ?_)
  simp_rw [layer, ← cancel _ (covers ha F).1]

private theorem separate (v : State) {F G H : Finset Lattice} (fg : F ⊆ G) (gh : G ⊆ H) :
    between v (G \ F) (H \ G) =
      between v G (H \ G) - (between v F H - between v F G) := by
  simp only [between, ← Finset.sum_sdiff_eq_sub gh, Finset.sum_sdiff_eq_sub fg,
    Finset.sum_sub_distrib]

/-- Keep only the newly added sources. Their signed transfer to the
next new destinations has the very same limit. -/
theorem step_two (h : Run u g s T) (hr : r ∈ Set.Ico s T) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun F => ∫ t in r..T, between (u t) (layer a F) (layer b (advance a F)))
      atTop (𝓝 (TerminalMass.gap u g s T)) := by
  let G := advance a
  have one := finite h hr (by positivity) (covers ha)
  have twice : ∀ F, Covers a⁻¹ F (advance b (G F)) := fun F =>
    ⟨(covers ha F).1.trans (covers hb (G F)).1, fun q hq =>
      (covers ha F).2 q (fun mem => hq ((covers hb (G F)).1 mem))⟩
  have two := finite h hr (by positivity) twice
  have lim := ((near h hr hb).comp (advance_atTop a)).sub (two.sub one)
  rw [sub_self,sub_zero] at lim
  refine lim.congr' (Eventually.of_forall fun F => ?_)
  dsimp only [Function.comp_apply,layer,G]
  have I := between_integrable h hr
  simp_rw [separate _ (covers ha F).1 (covers hb (advance a F)).1,
    intervalIntegral.integral_sub (I _ _) ((I _ _).sub (I _ _)),
    intervalIntegral.integral_sub (I _ _) (I _ _)]

theorem step (h : Run u g s T) (hr : r ∈ Set.Ico s T) (ha : 0 < a) :
    Tendsto (fun F => ∫ t in r..T, between (u t) (layer a F) (layer a (advance a F)))
      atTop (𝓝 (TerminalMass.gap u g s T)) :=
  step_two h hr ha ha

end
end APulso.CutFlow
