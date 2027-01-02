import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Topology

/-! When may the reader choose the particle? These results take
analyticity or common horizontal transport as hypotheses. The
application to the sideways kick is in docs/mark-one-particle.md. -/

namespace APulso.OneParticle
open MeasureTheory Set
noncomputable section

private theorem apart {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) {x : ℝ} (hne : f x ≠ g x) :
    ∀ᵐ y ∂volume, f y ≠ g y := by
  rcases hf.eqOn_or_eventually_ne_of_preconnected hg isPreconnected_univ with eq | rare
  · exact (hne (eq (mem_univ x))).elim
  · have le : ae (volume : Measure ℝ) ≤ Filter.codiscreteWithin (univ : Set ℝ) := by
      simpa only [Measure.restrict_univ] using
        (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ)
    exact le rare

variable {R : Type*} {D : R → ℝ × ℝ → ℝ}

/-- If one particle separates the possibilities, almost every particle
does. In coordinates (y,x), we need analyticity down one meridian and
along every latitude. -/
theorem almost_every [Countable R] {p : ℝ × ℝ}
    (known : Function.Injective fun a => D a p)
    (cont : ∀ a, Continuous (D a))
    (vert : ∀ a, AnalyticOnNhd ℝ (fun y => D a (y,p.2)) univ)
    (horiz : ∀ a y, AnalyticOnNhd ℝ (fun x => D a (y,x)) univ) :
    ∀ᵐ z ∂(volume.prod volume), Function.Injective (fun a => D a z) := by
  have all : ∀ᵐ z ∂(volume.prod volume), ∀ a b, D a z = D b z → a = b := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases same : a = b
    · exact Filter.Eventually.of_forall fun _ _ => same
    have pair : ∀ᵐ z ∂(volume.prod volume), D a z ≠ D b z := by
      have meas : MeasurableSet {z | D a z ≠ D b z} :=
        (measurableSet_eq_fun (cont a).measurable (cont b).measurable).compl
      apply (Measure.ae_prod_iff_ae_ae meas).mpr
      filter_upwards [apart (vert a) (vert b) (x := p.1) (known.ne same)] with y hy
      exact apart (horiz a y) (horiz b y) (x := p.2) hy
    exact pair.mono fun _ h eq => (h eq).elim
  exact all.mono fun _ h _ _ => h _ _

/-- At a good label a positive reporting tolerance works for the
entire finite list. It can depend on the label. -/
theorem precision [Fintype R] {f : R → ℝ} (good : Function.Injective f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b : R, ∀ r : ℝ,
      |r - f a| ≤ ε → |r - f b| ≤ ε → a = b := by
  classical
  let pairs := (Finset.univ : Finset (R × R)).filter (fun z => z.1 ≠ z.2)
  by_cases some : pairs.Nonempty
  · obtain ⟨p, hp, least⟩ :=
      Finset.exists_min_image pairs (fun z => |f z.1 - f z.2|) some
    have pos := abs_pos.mpr (sub_ne_zero.mpr (good.ne (Finset.mem_filter.mp hp).2))
    refine ⟨|f p.1 - f p.2|/3, by positivity, ?_⟩
    intro a b r ha hb
    by_contra ne
    have low : |f p.1 - f p.2| ≤ |f a - f b| := least (a,b) (by simp [pairs, ne])
    have high := abs_sub_le (f a) r (f b)
    rw [abs_sub_comm (f a) r] at high
    linarith
  · refine ⟨1, one_pos, fun a b _ _ _ => ?_⟩
    by_contra ne
    exact some ⟨(a,b), by simp [pairs, ne]⟩

variable {X T : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  [MeasurableSpace X] [MeasurableSpace T] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure T} [SFinite ν]

/-- Use the vertical velocity difference u and the common horizontal
particle map φ. If u has mean zero at each time, some starting point
has zero difference even in lifted displacement. -/
theorem same_particle (φ : T → X ≃ᵐ X) (u : T → X → ℝ)
    (area : ∀ t, MeasurePreserving (φ t) μ μ)
    (mean : ∀ t, (∫ x, u t x ∂μ) = 0)
    (bill : Integrable (fun p : X × T => u p.2 (φ p.2 p.1)) (μ.prod ν))
    (cont : Continuous fun x => ∫ t, u t (φ t x) ∂ν) :
    ∃ x, (∫ t, u t (φ t x) ∂ν) = 0 := by
  let gap := fun x => ∫ t, u t (φ t x) ∂ν
  have zero : (∫ x, gap x ∂μ) = 0 := by
    unfold gap
    rw [integral_integral_swap (f := fun x t => u t (φ t x)) bill]
    simp_rw [fun t => (area t).integral_comp' (u t), mean, integral_zero]
  have h : Integrable gap μ := bill.integral_prod_left
  obtain ⟨a, ha⟩ := exists_le_integral h
  obtain ⟨b, hb⟩ := exists_integral_le h
  rw [zero] at ha hb
  exact intermediate_value_univ a b cont ⟨ha,hb⟩

omit [PreconnectedSpace X] [IsProbabilityMeasure μ] in
/-- Every fixed positive tolerance leaves a set of positive measure
on which the same reading is possible in both experiments. -/
theorem near [μ.IsOpenPosMeasure] {gap : X → ℝ}
    (cont : Continuous gap) (matchPoint : ∃ x, gap x = 0)
    {ε : ℝ} (pos : 0 < ε) : 0 < μ {x | |gap x| < ε} := by
  obtain ⟨x,hx⟩ := matchPoint
  exact (isOpen_lt cont.abs continuous_const).measure_pos μ ⟨x, by simpa [hx]⟩

end
end APulso.OneParticle
