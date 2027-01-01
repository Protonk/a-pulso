import APulso.HistoryCost

/-! Resolve the work left after erasure into ordered transfers.
The history test alone respects reversal, even if the finite cut
contains just one sign of a Fourier key. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Finset
noncomputable section

variable {V : Lattice → ℝ} {A : ℝ} {v : State} {S : Finset Lattice} {i : Lattice}

theorem keptEdge_summable (V : Lattice → ℝ) (A : ℝ) (v : State) (S : Finset Lattice)
    (i : Lattice) : Summable (fun p => keptEdge V A v S p i) := by
  refine Summable.of_norm_bounded (received v i).summable.norm ?_
  intro p
  unfold keptEdge
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem kept_received (V : Lattice → ℝ) (A : ℝ) (v : State) (S : Finset Lattice)
    (i : Lattice) : HasSum (fun p => keptEdge V A v S p i) (keptWork V A v S i) :=
  (keptEdge_summable V A v S i).hasSum

theorem keptWork_error_le (V : Lattice → ℝ) (A : ℝ) (v : State) (S : Finset Lattice)
    (i : Lattice) : |LineWork.work v i - keptWork V A v S i| ≤
      ∑' p, |edge v p i - keptEdge V A v S p i| := by
  have diff := (received v i).sub (kept_received V A v S i)
  rw [← diff.tsum_eq]
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm diff.summable.norm

theorem keptWork_pos (h : 0 < keptWork V A v S i) :
    ∃ p, Present V A v p i ∧ p ∉ S ∧ 0 < edge v p i := by
  by_contra! none
  apply h.not_ge
  apply tsum_nonpos
  intro p
  unfold keptEdge
  split
  · rename_i yes
    exact none p yes.1 yes.2
  · exact le_rfl

theorem keptWork_neg (h : keptWork V A v S i < 0) :
    ∃ p, Present V A v p i ∧ p ∉ S ∧ edge v p i < 0 := by
  by_contra! none
  apply h.not_ge
  apply tsum_nonneg
  intro p
  unfold keptEdge
  split
  · rename_i yes
    exact none p yes.1 yes.2
  · exact le_rfl

/-- Reversal exchanges the endpoints and reflects the transporting key. -/
theorem Present.swap (allow : Allowance V) {p : Lattice} (h : Present V A v p i) :
    Present V A v i p := by
  refine ⟨h.2.1,h.1,?_⟩
  rw [Above,← neg_sub i p,allow.even,Brocot.mirror_norm v.property.1]
  exact h.2.2

theorem kept_reverse (allow : Allowance V) (A : ℝ) (v : State) (p i : Lattice) :
    keptEdge V A v ∅ p i = -keptEdge V A v ∅ i p := by
  have same : Present V A v p i ↔ Present V A v i p :=
    ⟨Present.swap allow,Present.swap allow⟩
  by_cases hit : Present V A v i p
  · simpa [keptEdge,same,hit] using reverse v p i
  · simp [keptEdge,same,hit]

theorem kept_internal (allow : Allowance V) (A : ℝ) (v : State) (F : Finset Lattice) :
    ∑ i ∈ F, ∑ p ∈ F, keptEdge V A v ∅ p i = 0 := by
  have anti : (∑ i ∈ F, ∑ p ∈ F, keptEdge V A v ∅ p i) =
      -(∑ i ∈ F, ∑ p ∈ F, keptEdge V A v ∅ p i) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => kept_reverse allow A v _ _
  linarith only [anti]

/-- The remaining outward work goes exactly to the complement. Arbitrary
extra erasures at each output need not have this property. -/
theorem kept_cross (allow : Allowance V) (A : ℝ) (v : State) (F : Finset Lattice) :
    HasSum (fun i => if i ∈ F then (0:ℝ) else ∑ p ∈ F, keptEdge V A v ∅ p i)
      (-(∑ p ∈ F, keptWork V A v ∅ p)) := by
  let f i := ∑ p ∈ F, keptEdge V A v ∅ p i
  have total : HasSum f (-(∑ p ∈ F, keptWork V A v ∅ p)) := by
    rw [← sum_neg_distrib]
    exact hasSum_sum (s := F) fun p _ =>
      (kept_received V A v ∅ p).neg.congr_fun (kept_reverse allow A v p)
  have inside : HasSum (fun i => if i ∈ F then f i else 0) (∑ i ∈ F, f i) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := F) (fun i _ => hasSum_ite_eq i (f i))
  rw [show ∑ i ∈ F, f i = 0 from kept_internal allow A v F] at inside
  have diff := total.sub inside
  rw [sub_zero] at diff
  exact diff.congr_fun fun i => by by_cases h : i ∈ F <;> simp [h,f]

end
end APulso.CutFlow
