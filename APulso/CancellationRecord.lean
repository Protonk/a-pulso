import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.Module.Cardinality

/-! For a finite family of analytic residuals, a generic observation
recovers exactly the indices vanishing throughout the interval. A
deletion of every input can provide the always-zero residual. -/

namespace APulso.CancellationRecord
open Set Filter Topology

variable {ι V : Type*} [NormedAddCommGroup V]
  {f : ι → ℝ → V} {I J : Set ℝ}

/-- Indices giving zero for the whole observation period. -/
def record (f : ι → ℝ → V) (I : Set ℝ) : Set ι := {i | EqOn (f i) 0 I}

/-- All indices giving zero at the specified date. -/
def instant (f : ι → ℝ → V) (t : ℝ) : Set ι := {i | f i t = 0}

theorem subset_instant {t : ℝ} (ht : t ∈ I) : record f I ⊆ instant f t :=
  fun _ h => h ht

variable [NormedSpace ℝ V]

/-- A nonempty open subinterval gives the same record, even for an
infinite collection of indices. -/
theorem restrict (conn : IsPreconnected I) (an : ∀ i, AnalyticOnNhd ℝ (f i) I)
    (sub : J ⊆ I) (op : IsOpen J) (ne : J.Nonempty) : record f J = record f I := by
  obtain ⟨t, ht⟩ := ne
  ext i
  constructor
  · intro hi
    apply (an i).eqOn_zero_of_preconnected_of_eventuallyEq_zero conn (sub ht)
    filter_upwards [op.mem_nhds ht] with u hu
    exact hi hu
  · exact fun hi => EqOn.mono sub hi

private theorem one_index (conn : IsPreconnected I)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) I) (i : ι) :
    ∀ᶠ t in codiscreteWithin I, i ∈ instant f t ↔ i ∈ record f I := by
  rcases (an i).eqOn_zero_or_eventually_ne_zero_of_preconnected conn with h | h
  · filter_upwards [self_mem_codiscreteWithin I] with t ht
    exact iff_of_true (h ht) h
  · filter_upwards [h, self_mem_codiscreteWithin I] with t hn ht
    exact iff_of_false hn (fun hi => hn (hi ht))

/-- Outside one locally finite exceptional set all answers agree
simultaneously with the whole-interval record. -/
theorem simultaneous [Finite ι] (conn : IsPreconnected I)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) I) :
    ∀ᶠ t in codiscreteWithin I, instant f t = record f I := by
  filter_upwards [eventually_all.mpr (one_index conn an)] with t ht
  exact Set.ext ht

theorem finite_exceptions [Finite ι] (conn : IsPreconnected I)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) I) (sub : J ⊆ I) (compact : IsCompact J) :
    {t ∈ J | instant f t ≠ record f I}.Finite :=
  compact.finite_sdiff_of_mem_codiscreteWithin
    ((simultaneous conn an).filter_mono (codiscreteWithin_mono sub))

/-- Even if the choice changes at every observation, observations
accumulating at a date of I force one fixed choice throughout I. -/
theorem fixed_of_frequently [Finite ι] (conn : IsPreconnected I)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) I) {P : ι → Prop} {t : ℝ} (ht : t ∈ I)
    (often : ∃ᶠ u in 𝓝[≠] t, u ∈ I ∧ ∃ i ∈ instant f u, P i) :
    ∃ i ∈ record f I, P i := by
  have near := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp (simultaneous conn an) t ht
  obtain ⟨u, ⟨hu, i, hi, ok⟩, eq⟩ := (often.and_eventually near).exists
  exact ⟨i, (eq.resolve_right fun h => h hu) ▸ hi, ok⟩

/-- With countably many tests the exceptional dates can accumulate. -/
theorem countable_exceptions [Countable ι] (conn : IsPreconnected I)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) I) :
    {t ∈ I | instant f t ≠ record f I}.Countable := by
  let good (i : ι) := {t | i ∈ instant f t ↔ i ∈ record f I}
  have each (i) : ((good i)ᶜ ∩ I).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    apply isDiscrete_of_codiscreteWithin
    rw [compl_compl]
    exact one_index conn an i
  refine (countable_iUnion each).mono ?_
  rintro t ⟨ht, bad⟩
  by_contra none
  apply bad
  ext i
  change t ∈ good i
  exact Classical.byContradiction fun err => none (mem_iUnion.mpr ⟨i, err, ht⟩)

theorem exists_simultaneous [Countable ι] (conn : IsPreconnected I)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) I)
    (sub : J ⊆ I) (op : IsOpen J) (ne : J.Nonempty) :
    ∃ t ∈ J, instant f t = record f I := by
  obtain ⟨t, good, ht⟩ := ((countable_exceptions conn an).dense_compl ℝ).exists_mem_open op ne
  exact ⟨t, ht, Classical.byContradiction fun bad => good ⟨sub ht, bad⟩⟩

/-- Minimum cost among the feasible choices. The minimum is attained
when the feasible set includes, for example, deletion of all inputs. -/
noncomputable def price (cost : ι → ℕ) (S : Set ι) : ℕ := sInf (cost '' S)

theorem price_spec (cost : ι → ℕ) {S : Set ι} (ne : S.Nonempty) :
    (∃ i ∈ S, cost i = price cost S) ∧ ∀ i ∈ S, price cost S ≤ cost i :=
  ⟨Nat.sInf_mem (ne.image cost), fun _ hi => Nat.sInf_le (mem_image_of_mem cost hi)⟩

theorem generic_price [Finite ι] (conn : IsPreconnected I)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) I) (cost : ι → ℕ) :
    ∀ᶠ t in codiscreteWithin I, price cost (instant f t) = price cost (record f I) :=
  (simultaneous conn an).mono fun _ eq => congrArg (price cost) eq

/-- On every open subinterval the largest instantaneous minimum equals
the least cost of one fixed choice that works for the whole interval. -/
theorem greatest_price [Countable ι] (conn : IsPreconnected I)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) I) (cost : ι → ℕ) (feasible : (record f I).Nonempty)
    (sub : J ⊆ I) (op : IsOpen J) (ne : J.Nonempty) :
    IsGreatest ((fun t => price cost (instant f t)) '' J) (price cost (record f I)) := by
  obtain ⟨t, ht, eq⟩ := exists_simultaneous conn an sub op ne
  refine ⟨⟨t, ht, congrArg (price cost) eq⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨i, hi, same⟩ := (price_spec cost feasible).1
  exact (Nat.sInf_le (mem_image_of_mem cost (subset_instant (sub hu) hi))).trans_eq same

end APulso.CancellationRecord
