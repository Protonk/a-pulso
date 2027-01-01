import APulso.HistoryOrders

/-! Keep a strict net receipt between two observations while erasing
a moving list of orders. Only membership on the open interval needs
to be measurable, and only there does the bound on the list apply. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter MeasureTheory
noncomputable section

variable {u g : ℝ → State} {V B : Lattice → ℝ} {s b₀ T x y A l ε : ℝ}
    {k : ℕ} {i : Lattice}

/-- For each input the history test is open relative to the observation
interval. The extra erasure may change on any measurable set there. -/
theorem keptWork_measurable (run : Run u g s T) (sx : s ≤ x) (yt : y ≤ T)
    (B : Lattice → ℝ) (A : ℝ) (i : Lattice) (F : ℝ → Finset Lattice)
    (meas : ∀ p, MeasurableSet {z : Ioo x y | p ∈ F z}) :
    Measurable (fun z : Ioo x y => keptWork B A (u z) (F z) i) := by
  have sub : Ioo x y ⊆ Ioo s T := Ioo_subset_Ioo sx yt
  have high (q) : IsOpen {z : Ioo x y | Above B A (u z) q} := by
    have c : Continuous (fun z : Ioo x y => (u z).val q) :=
      continuousOn_iff_continuous_domRestrict.mp ((run.lipschitz q).continuousOn.mono
        (sub.trans Ioo_subset_Ico_self))
    exact isOpen_lt continuous_const c.norm
  apply Measurable.tsum (f := fun p (z : Ioo x y) => keptEdge B A (u z) (F z) p i)
  intro p
  have hit : IsOpen {z : Ioo x y | Present B A (u z) p i} :=
    (high i).inter ((high p).inter (high (i-p)))
  have edge_cont : Continuous (fun z : Ioo x y => edge (u z) p i) :=
    continuousOn_iff_continuous_domRestrict.mp ((continuous run p i).mono sub)
  exact Measurable.ite (hit.measurableSet.inter (meas p).compl)
    edge_cont.measurable measurable_const

private theorem work_interval (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y)
    (yt : y < T) (i : Lattice) :
    IntervalIntegrable (fun z => LineWork.work (u z) i) volume x y := by
  have arc := (run.arc y ⟨sx.trans xy,yt⟩).restrict sx le_rfl
  exact (((OutputMass.row_cont arc.regular i).inner (𝕜 := ℝ)
    (PairDuhamel.nonlinear_cont arc i)).const_mul 2).intervalIntegrable_of_Icc xy

/-- Dominate the difference from the recorded work by the history cost. -/
theorem Orders.keptWork_integrable (h : Orders u g s b₀ T V B A l ε k)
    (sx : s ≤ x) (xy : x ≤ y) (yt : y < T) (i : Lattice) (F : ℝ → Finset Lattice)
    (size : ∀ z ∈ Ioo x y, (F z).card ≤ k)
    (meas : ∀ p, MeasurableSet {z : Ioo x y | p ∈ F z}) :
    IntervalIntegrable (fun z => keptWork B A (u z) (F z) i) volume x y := by
  have work := work_interval h.run sx xy yt i
  have charge := h.bandError.integrable sx xy yt i
  have diff : IntervalIntegrable
      (fun z => LineWork.work (u z) i - keptWork B A (u z) (F z) i) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le xy] at work charge ⊢
    have retained : AEMeasurable (fun z => keptWork B A (u z) (F z) i)
        (volume.restrict (Ioo x y)) :=
      aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
        (keptWork_measurable h.run sx yt.le B A i F meas)
    refine Integrable.mono' charge (work.aestronglyMeasurable.sub retained.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs]
    exact keptWork_le_history h.allowance h.factor (size z hz) (u z) i
  simpa only [sub_sub_cancel] using work.sub diff

/-- Compare signed integrals without interchanging time integration
with the infinite sum of ordered transfers. -/
theorem Orders.net_error (h : Orders u g s b₀ T V B A l ε k)
    (sx : s ≤ x) (xy : x ≤ y) (yt : y < T) (i : Lattice) (F : ℝ → Finset Lattice)
    (size : ∀ z ∈ Ioo x y, (F z).card ≤ k)
    (meas : ∀ p, MeasurableSet {z : Ioo x y | p ∈ F z}) :
    |(∫ z in x..y, LineWork.work (u z) i) - (∫ z in x..y, keptWork B A (u z) (F z) i)| ≤
      ∫ z in x..y, historyCost B A k (u z) i := by
  have work := work_interval h.run sx xy yt i
  have kept := h.keptWork_integrable sx xy yt i F size meas
  rw [← intervalIntegral.integral_sub work kept,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm xy).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo xy (work.sub kept).norm
      (h.bandError.integrable sx xy yt i) ?_)
  intro z hz
  rw [Real.norm_eq_abs]
  exact keptWork_le_history h.allowance h.factor (size z hz) (u z) i

/-- The strict integrated guard forces a positive signed receipt
after the history test and any permitted choice of additional erasures. -/
theorem Orders.net (h : Orders u g s b₀ T V B A l ε k)
    (sx : s ≤ x) (xy : x < y) (yt : y < T)
    (guard : (∫ z in x..y, historyCost B A k (u z) i) < gain u x y i)
    (F : ℝ → Finset Lattice) (size : ∀ z ∈ Ioo x y, (F z).card ≤ k)
    (meas : ∀ p, MeasurableSet {z : Ioo x y | p ∈ F z}) :
    0 < ∫ z in x..y, keptWork B A (u z) (F z) i := by
  have nn : 0 ≤ ∫ z in x..y, historyCost B A k (u z) i :=
    intervalIntegral.integral_nonneg xy.le fun z _ => h.bandError.nn i z
  simp only [gain,out,Finset.sum_singleton,intervalIntegral.integral_neg,neg_neg] at guard
  have paid := (lt_max_iff.mp guard).resolve_right nn.not_gt
  have diff := (le_abs_self _).trans_lt ((h.net_error sx xy.le yt i F size meas).trans_lt paid)
  linarith only [diff]

/-- With no extra erasures the history restriction alone preserves
net receipt. -/
theorem Orders.net_empty (h : Orders u g s b₀ T V B A l ε k)
    (sx : s ≤ x) (xy : x < y) (yt : y < T)
    (guard : (∫ z in x..y, historyCost B A k (u z) i) < gain u x y i) :
    0 < ∫ z in x..y, keptWork B A (u z) ∅ i :=
  h.net sx xy yt guard (fun _ => ∅) (by simp) (by simp)

end
end APulso.CutFlow
