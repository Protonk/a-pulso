import APulso.Primitive

/-! A regular forced path on a physical time interval. A cell can
straddle a kick, so the cell's left endpoint and the start of the
piece being compared need not coincide. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set
noncomputable section

structure Arc (v : ℝ → State) (f : ℝ → Coeffs) (L U : ℝ) : Prop where
  regular : ContinuousOn (fun t => hilbert3 (v t)) (Icc L U)
  equation : ∀ t ∈ Ico L U, ∀ k, HasDerivWithinAt (fun s => (v s).val k)
    (vectorField 1 (v t).val k + f t k) (Ici t) t

theorem Arc.restrict {v : ℝ → State} {f : ℝ → Coeffs} {L H s t : ℝ}
    (hv : Arc v f L H) (hs : L ≤ s) (ht : t ≤ H) : Arc v f s t :=
  ⟨hv.regular.mono (Icc_subset_Icc hs ht),
    fun x hx => hv.equation x ⟨hs.trans hx.1,hx.2.trans_le ht⟩⟩

/-- Remove the impulse not yet delivered by the cell's closing kick. -/
def offset (v P : ℝ → State) (c t : ℝ) : State :=
  stateDifference (v t) (stateDifference (P t) (P c))

/-- Rebase a piece at s while retaining the original cell anchor c. -/
def segment (v P : ℝ → State) (c s x : ℝ) : State := offset v P c (s+x)

def arcWeight (v : ℝ → State) (s t : ℝ) : ℝ :=
  Real.exp (-(∫ x in s..t, wiener (v x).val ^ 2))

def cellRate (H F M : ℝ) : ℝ := (1 + 2*M + F*H) * F

theorem Arc.mass_bound {v : ℝ → State} {f : ℝ → Coeffs} {L U : ℝ} (hv : Arc v f L U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc L U, wiener (v t).val ≤ M := by
  have c := (path_masses hv.regular (fun t _ => (v t).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image c
  exact ⟨max 0 M, le_max_left _ _, fun t ht =>
    (hM (mem_image_of_mem _ ht)).trans (le_max_right _ _)⟩

end
end APulso
