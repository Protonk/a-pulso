import APulso.TallySelect

/-! The two intervals have different currencies for omitted work. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

theorem prune_bills {F : Finset Lattice} {q v X Y : Lattice → ℝ} {D Z c : ℝ}
    (cp : 0 < c) (zp : 0 < Z) (vp : ∀ i ∈ F, 0 < v i)
    (xn : ∀ i ∈ F, 0 ≤ X i) (yn : ∀ i ∈ F, 0 ≤ Y i)
    (large : Z/2 ≤ ∑ i ∈ F, q i) (moment : (∑ i ∈ F, q i^2/v i) ≤ D)
    (early : D*(∑ i ∈ F, X i) ≤ c/64*Z^2) (late : (∑ i ∈ F, Y i) ≤ c/64*Z) :
    ∃ G ⊆ F, Z/4 ≤ (∑ i ∈ G, q i) ∧ ∀ i ∈ G, X i ≤ c*v i ∧ Y i ≤ c*q i := by
  have dn := (Finset.sum_nonneg fun i hi =>
    div_nonneg (sq_nonneg _) (vp i hi).le).trans moment
  have drop (G) (sub : G ⊆ F) (bad : ∀ i ∈ G, ¬ X i ≤ c*v i) : (∑ i ∈ G, q i) ≤ Z/8 := by
    have cs : (∑ i ∈ G, q i)^2 ≤ D*(∑ i ∈ G, v i) := by
      refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul G (f := fun i => q i^2/v i) (g := v)
        (fun i hi => div_nonneg (sq_nonneg _) (vp i (sub hi)).le) (fun i hi => (vp i (sub hi)).le)
        (fun i hi => (div_mul_cancel₀ _ (vp i (sub hi)).ne').symm.le)).trans ?_
      exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun i hi _ => div_nonneg (sq_nonneg _) (vp i hi).le)).trans moment)
        (Finset.sum_nonneg fun i hi => (vp i (sub hi)).le)
    have small : c*(∑ i ∈ G, v i) ≤ ∑ i ∈ F, X i := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun i hi => (lt_of_not_ge (bad i hi)).le).trans
        (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => xn i hi))
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ cp
    linarith only [early, mul_le_mul_of_nonneg_left cs cp.le, mul_le_mul_of_nonneg_left small dn]
  obtain ⟨S,sf,first,keep⟩ := retain_rows F q (fun i => X i ≤ c*v i) (Z/8) drop
  have drop' (G) (sub : G ⊆ S) (bad : ∀ i ∈ G, ¬ Y i ≤ c*q i) : (∑ i ∈ G, q i) ≤ Z/8 := by
    apply le_of_mul_le_mul_left _ cp
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => (lt_of_not_ge (bad i hi)).le).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (sub.trans sf) (fun i hi _ => yn i hi)).trans ?_)
    linarith only [late,mul_pos cp zp]
  obtain ⟨G,gs,second,keep'⟩ := retain_rows S q (fun i => Y i ≤ c*q i) (Z/8) drop'
  exact ⟨G,gs.trans sf,by linarith only [large,keep,keep'],fun i hi => ⟨first i (gs hi),second i hi⟩⟩

end
end APulso.CutFlow
