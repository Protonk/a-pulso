import APulso.ForcedEquation
import APulso.ForcedRegular

/-! Local existence for a continuous H⁵ force. The restart interval is
uniform for all initial fields in an H³ ball, including restarts at
arbitrary physical times in the prescribed forcing interval. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.LocalH3 Toromi.TimeDuhamel Toromi.MildRestart Toromi.MildEquation Set
noncomputable section

namespace Forced

private theorem short {B : ℝ} (hB : 0 ≤ B) : time B ≤ 1 := by
  have h : 0 < 512 * (1+B) := by positivity
  exact pow_le_one₀ (by positivity : 0 ≤ 1 / (512 * (1+B))) ((div_le_one h).mpr (by linarith))

/-- Picard iteration takes place entirely at order three. We use order
five to certify the values of its limit as admissible restart states. -/
theorem local_arc {g : ℝ → State} (cg : Continuous (fun t => hilbert5 (g t)))
    {B M : ℝ} (hB : 0 ≤ B) (mass : ∀ t, ‖hilbert3 (g t)‖ ≤ M)
    (a : State) (budget : ‖hilbert3 a‖ + M ≤ B) :
    ∃ v : ℝ → State, v 0 = a ∧ Arc v (fun t => (g t).val) 0 (time B) := by
  let A := Primitive.encode a
  let G t := Primitive.encode (g t)
  have cG : Continuous G := cg.subtype_mk (fun t => (G t).property)
  have datum : ‖linear (lower A) (lower.continuous.comp cG) (time B)‖ ≤ B := by
    have bound (t : ℝ) : ‖(lower ∘ G) t‖ ≤ M := by
      change ‖(lower (Primitive.encode (g t))).val‖ ≤ M
      rw [lower_encode]
      exact mass t
    apply (linear_bound _ _ bound (short hB)).trans
    change ‖(lower (Primitive.encode a)).val‖ + M ≤ B
    rwa [lower_encode]
  obtain ⟨u, ⟨small, mild⟩, _⟩ := local_fixed_point hB kernel _ datum
  obtain ⟨_, reg⟩ := linear_regular A cG (time B)
  have high := persistence hB reg small mild
  let hT := (time_pos hB).le
  let X := atTime hT u
  let v (t : ℝ) : State :=
    ⟨MildState.raw (X t), MildState.raw_admissible _, high (projIcc _ _ hT t)⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change MildState.raw (atTime hT u 0) = _
    rw [initial hT _ mild]
    exact raw_lower_encode a
  · have cv : Continuous (fun t => (X t).val) := continuous_subtype_val.comp
      (continuous_atTime hT u)
    apply cv.continuousOn.congr
    intro t _
    exact lp.ext (funext (MildState.raw_modes (X t)))
  · intro t ht k
    have d := equation hT _ mild k ht
    have source : MildState.raw ((lower ∘ G) t) = (g t).val := raw_lower_encode _
    rw [source] at d
    exact d

/-- Start at any physical time. Extend the source constantly outside
its prescribed interval to construct the fixed point, then restrict. -/
theorem restart {g : ℝ → State} {H : ℝ} (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    {B M : ℝ} (hB : 0 ≤ B) (mass : ∀ t ∈ Icc 0 H, ‖hilbert3 (g t)‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc 0 H) (a : State) (budget : ‖hilbert3 a‖ + M ≤ B) :
    ∃ v : ℝ → State, v s = a ∧ Arc v (fun t => (g t).val) s (min (s + time B) H) := by
  let clock (t : ℝ) := projIcc 0 H hH (s+t)
  let G t := g (clock t)
  have cG : Continuous (fun t => hilbert5 (G t)) :=
    cg.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
      (continuous_const.add continuous_id))) (fun t => (clock t).property)
  obtain ⟨u, start, arc⟩ := local_arc cG hB (fun t => mass _ (clock t).property) a budget
  refine ⟨fun t => u (t-s), by simpa only [sub_self] using start, ?_, ?_⟩
  · apply arc.regular.comp (f := fun t => t-s) (by fun_prop)
    intro t ht
    exact ⟨sub_nonneg.mpr ht.1, by linarith only [(le_min_iff.mp ht.2).1]⟩
  · intro t ht k
    obtain ⟨before, endTime⟩ := lt_min_iff.mp ht.2
    have here : t-s ∈ Ico 0 (time B) := ⟨sub_nonneg.mpr ht.1, by linarith⟩
    have src : G (t-s) = g t := by
      dsimp only [G, clock]
      rw [add_sub_cancel, projIcc_of_mem _ (show t ∈ Icc 0 H from ⟨hs.1.trans ht.1, endTime.le⟩)]
    have shift : HasDerivWithinAt (fun y => y-s) 1 (Ici t) t :=
      ((hasDerivAt_id t).sub_const s).hasDerivWithinAt
    have d := (arc.equation _ here k).scomp t shift
      (fun y (hy : t ≤ y) => sub_le_sub_right hy s)
    rw [one_smul, src] at d
    exact d

end Forced

/-- A common positive lifespan depending on the initial H³ bound and
the maximum H³ norm of the continuous prescribed force. -/
theorem forced_local {g : ℝ → State} {H : ℝ} (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 H, ∀ a : State, ‖hilbert3 a‖ ≤ K →
      ∃ v : ℝ → State, v s = a ∧ Arc v (fun t => (g t).val) s (min (s+δ) H) := by
  obtain ⟨M, bound⟩ := isCompact_Icc.bddAbove_image (Primitive.continuous3 cg).norm
  let B := max 0 (K+M)
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨time B, time_pos hB, ?_⟩
  intro s hs a ha
  exact Forced.restart hH cg hB (fun _ ht => bound (mem_image_of_mem _ ht)) hs a
    ((add_le_add_left ha M).trans (le_max_right _ _))

end
end APulso
