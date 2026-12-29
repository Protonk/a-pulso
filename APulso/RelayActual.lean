import APulso.RelayLate
import APulso.RelayMarks

/-! Equation (64) for the actual capped receipts, and the choice of one
late prefix for every subsequent test. The existence of a large current
selection is separate from the estimate on all such selections. -/

namespace APulso.RelayActual
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open RelayMarks RelayMotion RelayLate
variable {a : State} {b H s t α θ η M ε : ℝ} {depth : ℕ}
  {u v g : ℝ → State} {f : ℝ → Coeffs} {U : ℝ → ℝ}
  {S : Mask} {I : Finset Lattice}

/-- Use each input once in the receipt total, even if many current
splits use the same input. -/
def demand (u : ℝ → State) (s t θ η M : ℝ) (depth : ℕ) (I : Finset Lattice) :=
  total (u t) I (receipt u s θ η M depth t)

/-- No abstract receipt or scalar mass estimate appears among the
hypotheses. The lower bound is on current projected contributions. -/
theorem actual (arc : Arc u f s t) (st : s ≤ t) (ha : 0 < α) (ht : 0 < θ)
    (hd : 0 < depth) (sel : Selection S U s t) (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (ia : IntervalIntegrable (rate u U) volume s t)
    (large : Current (u t) I α)
    (roots : ∀ k ∈ I, k ∈ marked u s θ η M depth t) :
    0 < demand u s t θ η M depth I ∧
    total (u t) I (received u S s t) / demand u s t θ η M depth I ≤
      6 * Real.sqrt 312 / (θ * α) * Real.sqrt (bill u U s t) :=
  ratio arc st ha ht sel hu ia large (fun k hk => (passed hd (roots k hk)).le)

/-- The order of choices at the end of §1.33.19. Both the selected
orders and their allocation may be different at each receiving date.
The choices of threshold and depth can also be postponed. -/
def Small (a : State) (g : ℝ → State) (b H s : ℝ) (U : ℝ → ℝ) (θ α ε : ℝ) : Prop :=
  ∀ t u, Prefix a g b H t u → s ≤ t →
    ∀ S, Selection S U s t → ∀ I, Current (u t) I α →
    ∀ (η M : ℝ) (depth : ℕ), 0 < depth →
      (∀ k ∈ I, k ∈ marked u s θ η M depth t) →
      0 < demand u s t θ η M depth I ∧
      total (u t) I (received u S s t) / demand u s t θ η M depth I < ε

/-- The chosen date is attained and can itself be passed. No value
is assigned to the motion at the missed horizon. -/
theorem late (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (B : RelayLate.Budget a g b H U)
    (ht : 0 < θ) (ha : 0 < α) (he : 0 < ε) :
    ∃ r w, s ≤ r ∧ Prefix a g b H r w ∧
      (∃ t u, r < t ∧ Prefix a g b H t u) ∧ Small a g b H r U θ α ε := by
  obtain ⟨r,w,sr,pr,small⟩ := B.small base ht ha he
  refine ⟨r,w,sr,pr,pr.advance hb cg miss,?_⟩
  intro t u pt rt S sel I large η M d hd roots
  exact small t u pt rt S sel I large _ (fun k hk => (passed hd (roots k hk)).le)

/-- Each transported input serves just one output at a time. That
output is allowed to change with the date. No extra integrability
or cost hypothesis on the actual motion is required. -/
theorem switching (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none)
    (ht : 0 < θ) (ha : 0 < α) (he : 0 < ε) :
    ∃ r w, s ≤ r ∧ Prefix a g b H r w ∧ (∃ t u, r < t ∧ Prefix a g b H t u) ∧
      ∀ t u, Prefix a g b H t u → r ≤ t → ∀ S : Mask,
        (∀ k q, MeasurableSet {x | x ∈ Ioo r t ∧ q ∈ S x k}) →
        (∀ x ∈ Ioo r t, ∀ k j q, q ∈ S x k → q ∈ S x j → k = j) →
        ∀ I, Current (u t) I α → ∀ (η M : ℝ) (d : ℕ), 0 < d →
          (∀ k ∈ I, k ∈ marked u r θ η M d t) →
          0 < demand u r t θ η M d I ∧
          total (u t) I (received u S r t) / demand u r t θ η M d I < ε := by
  have B := constant a ((Primitive.continuous3 cg).mono (Icc_subset_Icc_left hb)) zero_le_one
  obtain ⟨r,w,sr,pr,after,small⟩ := late base hb cg miss B ht ha he
  exact ⟨r,w,sr,pr,after,fun t u pt rt S meas uniq =>
    small t u pt rt S (one_output meas uniq)⟩

end
end APulso.RelayActual
