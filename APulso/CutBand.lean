import APulso.CutSlope

/-! One finite set of coefficients witnesses a lower bound for the
squared slope throughout a compact interval of attained dates. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows Set Filter
noncomputable section

private theorem common_sum {X ι : Type} [TopologicalSpace X] [CompactSpace X]
    (f : ι → X → ℝ) (a : X → ℝ) {d : ℝ} (ct : ∀ i, Continuous (f i))
    (nn : ∀ i t, 0 ≤ f i t) (total : ∀ t, HasSum (fun i => f i t) (a t))
    (above : ∀ t, d < a t) : ∃ F : Finset ι, ∀ t, d ≤ ∑ i ∈ F, f i t := by
  let U (F : Finset ι) := {t | d < ∑ i ∈ F, f i t}
  have op (F : Finset ι) : IsOpen (U F) :=
    isOpen_lt continuous_const (continuous_finsetSum F fun i _ => ct i)
  have covered : univ ⊆ ⋃ F, U F := by
    intro t _
    obtain ⟨F,hF⟩ := ((total t).eventually (lt_mem_nhds (above t))).exists
    exact mem_iUnion.mpr ⟨F,hF⟩
  have mono : Monotone U := by
    intro F G fg t ht
    exact lt_of_lt_of_le (show d < ∑ i ∈ F, f i t from ht)
      (Finset.sum_le_sum_of_subset_of_nonneg fg (fun i _ _ => nn i t))
  obtain ⟨F,hF⟩ := isCompact_univ.elim_directed_cover U op covered mono.directed_le
  exact ⟨F,fun t => le_of_lt (show d < ∑ i ∈ F, f i t from hF (mem_univ t))⟩

variable {u g : ℝ → State} {s T : ℝ}

/-- Choose the finite list once, before integrating the row estimates.
The list may depend on the band width. -/
theorem finite_slope (run : Run u g s T) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hs : s ≤ T-2*h)
    (large : ∀ t ∈ Icc (T-2*h) (T-h), c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t)) :
    ∃ F : Finset Lattice, ∀ t ∈ Icc (T-2*h) (T-h),
      c / (4 * Real.sqrt h) ≤ ∑ p ∈ F, profile 1 (u t).val p ^ 2 := by
  let I := Icc (T-2*h) (T-h)
  have sub : I ⊆ Ico s T :=
    fun t ht => ⟨hs.trans ht.1, ht.2.trans_lt (sub_lt_self T hh)⟩
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (p : Lattice) (t : I) := profile 1 (u t).val p ^ 2
  have ct (p : Lattice) : Continuous (f p) := by
    have row : Continuous (fun t : I => (u t).val p) :=
      continuousOn_iff_continuous_domRestrict.mp ((run.lipschitz p).continuousOn.mono sub)
    exact (row.norm.const_mul (length p ^ 1)).pow 2
  have above (t : I) : c / (4 * Real.sqrt h) < Brocot.slopeSize (u t) := by
    have ht : T-t.val ≤ 2*h := by linarith only [t.property.1]
    have root : Real.sqrt (T-t.val) ≤ 2 * Real.sqrt h := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hh.le]
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have bound := mul_le_mul_of_nonneg_right root
      (show 0 ≤ Brocot.slopeSize (u t) from sq_nonneg _)
    linarith only [hc,large t t.property,bound]
  obtain ⟨F,hF⟩ := common_sum f (fun t => Brocot.slopeSize (u t)) ct
    (fun _ _ => sq_nonneg _) (fun t => Brocot.squares (u t) 1 (by decide)) above
  exact ⟨F,fun t ht => hF ⟨t,ht⟩⟩

end
end APulso.CutFlow
