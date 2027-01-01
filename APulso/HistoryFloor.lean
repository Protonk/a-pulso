import APulso.TallySelect

/-! The lower frequency cutoff pays for a second earlier receipt at
each selected output. One weighted summable tail suffices. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

theorem history_floor {E : Lattice → ℝ} (en : ∀ i, 0 ≤ E i)
    (finite : Summable (fun i => length i * E i)) {κ C σ : ℝ}
    (kp : 0 < κ) (cp : 0 < C) (sp : 0 < σ) :
    ∃ H : Finset Lattice, ∀ {F : Finset Lattice} {Q : ℝ} {v q : Lattice → ℝ},
      Disjoint F H → 0 < Q → (∀ p ∈ F, κ/4/C ≤ Q*length p) →
      (∀ p ∈ F, q p/2 ≤ v p) → κ/8*Q < ∑ p ∈ F, q p →
      ∃ G ⊆ F, (∀ p ∈ G, E p ≤ σ*v p/4) ∧ κ/2/8*Q < ∑ p ∈ G, q p := by
  let δ := (σ/8)*(κ/4/C)*(κ/16)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨H,high⟩ := (finite.hasSum.eventually_const_lt
    (sub_lt_self (∑' i, length i * E i) dp)).exists
  refine ⟨H,?_⟩
  intro F Q v q fresh qp cut height large
  have tail (G) (sub : G ⊆ F) : (∑ i ∈ G, length i * E i) ≤ δ := by
    have total := finite.sum_le_tsum (G ∪ H) (fun i _ => mul_nonneg (norm_nonneg _) (en i))
    rw [Finset.sum_union (fresh.mono_left sub)] at total
    linarith! only [total,high]
  have drop (G) (sub : G ⊆ F) (bad : ∀ i ∈ G, ¬ E i ≤ σ*v i/4) :
      (∑ i ∈ G, q i) ≤ κ/16*Q := by
    have rp : 0 < σ/8*(κ/4/C) := by positivity
    apply le_of_mul_le_mul_left _ rp
    rw [Finset.mul_sum]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (tail G sub) qp.le).trans_eq
      (by unfold δ; ring))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have cheap : σ/8*q i ≤ E i := by
      linarith only [lt_of_not_ge (bad i hi),mul_le_mul_of_nonneg_left (height i (sub hi)) sp.le]
    calc
      _ = (κ/4/C)*(σ/8*q i) := by ring
      _ ≤ (κ/4/C)*E i := mul_le_mul_of_nonneg_left cheap (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (cut i (sub hi)) (en i)).trans_eq (by ring)
  obtain ⟨G,sub,low,ret⟩ := retain_rows F q (fun i => E i ≤ σ*v i/4) _ drop
  exact ⟨G,sub,low,by linarith only [large,ret]⟩

end
end APulso.CutFlow
