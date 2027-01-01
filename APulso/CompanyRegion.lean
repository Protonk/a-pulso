import APulso.CompanyTest

/-! Choose dates by the protected unweighted readings on the same
finite intersection. Integrate over the selected set before taking
credit for pairs. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

def companyReceipt (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (w : ℝ → ℝ) (z : ℝ × ℝ) :=
  ∑ i ∈ company F A G z, w z.1 * A i z.1

def companyGiving (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (z : ℝ × ℝ) :=
  ∑ i ∈ company F A G z, G i z.2

variable {J F : Finset Lattice} {A G P Q : Lattice → ℝ → ℝ} {U v W : Lattice → ℝ}
    {w : ℝ → ℝ} {a t b σ L C N Z D B M : ℝ} {Ω : Set (ℝ × ℝ)}

namespace CompanyRates

variable (h : CompanyRates J F A G P Q U v W w a t b σ L C N Z D B M)
include h

theorem measurable : AEMeasurable (companyReceipt F A G w) (companyMeasure a t b) ∧
    AEMeasurable (companyGiving F A G) (companyMeasure a t b) := by
  have wi := h.wi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.early.ordered] at wi
  have wm : AEStronglyMeasurable w (volume.restrict (Ioo a t)) := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable wi.aestronglyMeasurable).congr
    exact Eventually.of_forall fun x => Real.sqrt_sq (zero_le_one.trans (h.weight x))
  let μ := companyMeasure a t b
  have W' : AEMeasurable (fun z : ℝ × ℝ => w z.1) μ :=
    wm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have A' (i) (hi : i ∈ F) : AEMeasurable (fun z : ℝ × ℝ => A i z.1) μ :=
    (h.early.measurable_rate hi).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have G' (i) (hi : i ∈ F) : AEMeasurable (fun z : ℝ × ℝ => G i z.2) μ :=
    (h.late.measurable_rate hi).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have each (i) (hi : i ∈ F) :
      NullMeasurableSet {z : ℝ × ℝ | 0 < A i z.1 ∧ 0 < G i z.2} μ :=
    (nullMeasurableSet_lt aemeasurable_const (A' i hi)).inter
      (nullMeasurableSet_lt aemeasurable_const (G' i hi))
  constructor
  · unfold companyReceipt
    simpa only [Pi.mul_apply,company,Finset.sum_filter,Set.indicator,mem_ofPred_eq] using
      F.aemeasurable_fun_sum (fun i hi => (W'.mul (A' i hi)).indicator₀ (each i hi))
  · unfold companyGiving
    simpa only [company,Finset.sum_filter,Set.indicator,mem_ofPred_eq] using
      F.aemeasurable_fun_sum (fun i hi => (G' i hi).indicator₀ (each i hi))

end CompanyRates

theorem company_keep {X Y : ℝ} {μ : Measure (ℝ × ℝ)} {f g k : ℝ × ℝ → ℝ}
    (fm : AEMeasurable f μ) (gm : AEMeasurable g μ) (ki : Integrable k μ) (kn : ∀ z, 0 ≤ k z)
    (left : (∫ z, {z | f z ≤ X}.indicator k z ∂μ) ≤ σ^2/1280*Z)
    (right : (∫ z, {z | g z ≤ Y}.indicator k z ∂μ) ≤ σ^2/1280*Z)
    (price : σ^2/320*Z ≤ ∫ z, k z ∂μ) :
    let S := {z | X < f z ∧ Y < g z}
    NullMeasurableSet S μ ∧ σ^2/640*Z ≤ ∫ z, S.indicator k z ∂μ := by
  let S := {z | X < f z ∧ Y < g z}
  have sm : NullMeasurableSet S μ :=
    (nullMeasurableSet_lt aemeasurable_const fm).inter (nullMeasurableSet_lt aemeasurable_const gm)
  refine ⟨sm,?_⟩
  have u := ki.indicator₀ (nullMeasurableSet_le fm (aemeasurable_const (b := X)))
  have v := ki.indicator₀ (nullMeasurableSet_le gm (aemeasurable_const (b := Y)))
  have le := integral_mono ki ((u.add v).add (ki.indicator₀ sm)) (fun z => by
    have := kn z
    simp only [S,Set.indicator,Pi.add_apply,mem_ofPred_eq]
    split_ifs <;> first | linarith | grind)
  rw [integral_add' (u.add v) (ki.indicator₀ sm),integral_add' u v] at le
  linarith only [left,right,price,le]

end
end APulso.CutFlow
