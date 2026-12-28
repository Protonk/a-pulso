import APulso.DecisionStock

/-! Fix the launch allowance once. In the topology of pointwise
convergence it gives a compact set of coefficient sequences, including
those of infinite support. A closed constraint may keep observations
fixed while allowing all the other coefficients to vary together. -/

namespace APulso.Interference.Cosine
open Set Filter Topology

theorem stock_closed (M : ℝ) : IsClosed {c | Stock c M} := by
  simp only [Stock,ofPred_forall]
  apply isClosed_iInter
  intro S
  exact isClosed_le (continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (continuous_apply j).norm)) continuous_const

theorem stock_compact (M : ℝ) : IsCompact {c | Stock c M} := by
  have disks := isCompact_pi_infinite (fun j : ℤ =>
    isCompact_closedBall (0 : ℂ) (M / weight j))
  apply disks.of_isClosed_subset (stock_closed M)
  intro c hc j
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ (weight_pos j),mul_comm]
  simpa using hc {j}

/-- Either one finite list clears a common positive threshold at
every point, or one point makes every reading vanish. -/
theorem compact_alternative {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (compact : IsCompact K) (f : ℕ → X → ℝ)
    (cont : ∀ n, ContinuousOn (f n) K) :
    (∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∃ n ≤ N, ε ≤ |f n x|) ∨
    ∃ x ∈ K, ∀ n, f n x = 0 := by
  refine or_iff_not_imp_left.mpr fun done => ?_
  push Not at done
  let U (N : ℕ) := {x ∈ K | ∀ n ≤ N, |f n x| ≤ 1 / ((N:ℝ)+1)}
  have closed (N : ℕ) : IsClosed (U N) := by
    have eq : U N = ⋂ n ≤ N, {x ∈ K | |f n x| ≤ 1 / ((N:ℝ)+1)} := by
      ext x
      simp only [U,mem_ofPred_eq,mem_iInter]
      exact ⟨fun h n hn => ⟨h.1,h.2 n hn⟩,fun h =>
        ⟨(h N le_rfl).1,fun n hn => (h n hn).2⟩⟩
    rw [eq]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      compact.isClosed.isClosed_le (cont n).abs continuousOn_const
  have nested (N : ℕ) : U (N+1) ⊆ U N := by
    intro x hx
    refine ⟨hx.1, fun n hn => (hx.2 n (by omega)).trans ?_⟩
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    omega
  have nonempty (N : ℕ) : (U N).Nonempty := by
    obtain ⟨x,hx,small⟩ := done N (1 / ((N:ℝ)+1)) (by positivity)
    exact ⟨x,hx,fun n hn => (small n hn).le⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    U nested nonempty (compact.of_isClosed_subset (closed 0) (fun _ h => h.1)) closed
  have all := mem_iInter.mp hx
  refine ⟨x,(all 0).1,fun n => ?_⟩
  by_contra ne
  obtain ⟨N,hn,small⟩ := ((eventually_ge_atTop n).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (abs_pos.mpr ne))).exists
  exact small.not_ge ((all N).2 n hn)

theorem stock_alternative (M : ℝ) {C : Set (ℤ → ℂ)} (closed : IsClosed C)
    (f : ℕ → (ℤ → ℂ) → ℝ)
    (cont : ∀ n, ContinuousOn (f n) ({c | Stock c M} ∩ C)) :
    (∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ c, Stock c M → c ∈ C → ∃ n ≤ N, ε ≤ |f n c|) ∨
    ∃ c, Stock c M ∧ c ∈ C ∧ ∀ n, f n c = 0 := by
  simpa only [mem_inter_iff,mem_ofPred_eq,and_imp,and_assoc] using
    compact_alternative ((stock_compact M).inter_right closed) f cont

end APulso.Interference.Cosine
