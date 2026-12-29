import APulso.ResidueEligible

/-! Keep a whole pair whenever at least one of its orders survives.
This matters in a tie in length, where the two orders can record
different shorter keys. The component on surviving pairs retains
its sign before the heat integral is taken. -/

namespace APulso.ResidueRemainder
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot SupplyBound FourierProducts RelayMarks RelaySource
open RelayMotion (Mask interior received)
open RelayKernel (paid weight)
open ResidueEligible (mask source_integrable)
open Set MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section

def remaining (S T : Mask) : Mask :=
  fun r k => {q | q ∈ S r k ∧ ¬(q ∈ T r k ∧ k-q ∈ T r k)}

/-- Use the direction at t even when the earlier coefficient at k vanishes. -/
def signed (u : ℝ → State) (S : Mask) (s t : ℝ) (k : Lattice) :=
  paid s t (length k) fun r =>
    along (direction (u t) k) (SupplyLabels.total (u r) k (interior S s t r k))

variable {u : ℝ → State} {f : ℝ → Coeffs} {s θ η M t r δ : ℝ}
  {k q : Lattice} {depth : ℕ} {S T : Mask}

theorem reverse (h : q ∈ remaining (mask u s θ η M depth t) T r k) :
    k-q ∈ remaining (mask u s θ η M depth t) T r k :=
  ⟨ResidueEligible.reverse h.1, fun a => h.2 ⟨by simpa using a.2, a.1⟩⟩

theorem measurable
    (ms : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k})
    (mt : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ T r k}) (k q : Lattice) :
    MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ remaining S T r k} := by
  convert (ms k q).diff ((mt k q).inter (mt k (k-q))) using 1
  ext r
  simp only [remaining, mem_ofPred_eq, mem_sdiff, mem_inter_iff]
  tauto

/-- Integrability needs no count on the kept pairs. Absolute convergence
at a fixed output follows from the energy on the attained interval. -/
theorem integrable (arc : Arc u f s t) (st : s ≤ t)
    (ms : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k}) (k : Lattice) :
    IntervalIntegrable (fun r => weight (length k) t r *
      along (direction (u t) k) (SupplyLabels.total (u r) k (interior S s t r k))) volume s t := by
  apply IntervalIntegrable.continuousOn_mul (g := weight (length k) t)
    _ (RelayKernel.continuous _ _).continuousOn
  have m : AEStronglyMeasurable
      (fun r => SupplyLabels.total (u r) k (interior S s t r k)) (volume.restrict (Icc s t)) := by
    apply AEStronglyMeasurable.tsum (f := fun q r =>
      (interior S s t r k).indicator (incoming (u r) k) q)
    intro q
    exact ((incoming_cont arc k q).aestronglyMeasurable measurableSet_Icc).indicator (ms k q)
  have hi := (source_integrable arc st ms k).const_mul ‖direction (u t) k‖
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le st] at hi ⊢
  have c : Continuous (along (direction (u t) k)) :=
    Complex.continuous_re.comp (continuous_const.inner (𝕜 := ℂ) continuous_id)
  refine Integrable.mono' hi (c.comp_aestronglyMeasurable m) (Filter.Eventually.of_forall ?_)
  intro r
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  have sm := (incoming_sum (u r) k).summable.indicator (interior S s t r k)
  exact (norm_tsum_le_tsum_norm sm.norm).trans_eq
    (tsum_congr fun q => by simp only [indicator_apply]; split <;> simp)

private theorem split (x : State) (k : Lattice) {A G : Set Lattice} (sub : A ⊆ G) :
    SupplyLabels.total x k G =
      SupplyLabels.total x k A + SupplyLabels.total x k (G \ A) := by
  have sm := (incoming_sum x k).summable
  unfold SupplyLabels.total
  rw [← (sm.indicator A).tsum_add (sm.indicator (G \ A))]
  apply tsum_congr
  intro q
  by_cases h : q ∈ A
  · simp [h, sub h]
  simp [indicator_apply, h]

private theorem step (T : Mask) {j : ℕ}
    (mem : k ∈ marked u s θ η M (j+1) t) (hr : r ∈ Ioo s t) :
    let P := marked u s θ η M j
    let Q := stage u s θ η M P (RelayRank.cap (length k) - 1)
    let S := mask u s θ η M (j+1) t
    (1-η) * integrand u s η M P Q k t r ≤ weight (length k) t r *
      along (direction (u t) k) (SupplyLabels.total (u r) k (interior (remaining S T) s t r k)) +
      weight (length k) t r * d (u r) (interior T s t r) k := by
  intro P Q S
  let A := interior (remaining S T) s t r k
  let G := eligible k (P r) (Q r)
  have sub : A ⊆ G := fun _ h => h.2.1.2.2.1
  have symm : ∀ q ∈ G \ A, k-q ∈ G \ A := by
    rintro q ⟨hq,no⟩
    refine ⟨SupplyLabels.eligible_swap _ _ _ _ hq, ?_⟩
    intro keep
    exact no ⟨hr,by simpa using reverse keep.2⟩
  rw [integrand]
  by_cases pass : Passing u η M P Q k t r
  · rw [if_pos ⟨hr,pass⟩, mul_left_comm, show Real.exp (-(length k^2) * (t-r)) =
        weight (length k) t r by unfold RelayKernel.weight; congr 1; ring, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have unit := (direction_norm _ _ (occupied mem)).le
    have cost := ResidueEligible.covered (u r) unit (G \ A) (interior T s t r) symm (by
      intro q hq pos
      have keep : q ∈ S r k := ⟨hr,pass,hq.1,pos⟩
      have both : q ∈ T r k ∧ k-q ∈ T r k := by
        by_contra hn
        exact hq.2 ⟨hr,keep,hn⟩
      exact ⟨⟨hr,both.1⟩,hr,both.2⟩)
    have loss := SupplyLabels.deficit (u r) k unit G ∅
    simp only [notMem_empty, if_false, tsum_zero, add_zero, sdiff_empty] at loss
    change component u k t r ≤ excluded u P Q k r + _ at loss
    rw [split _ _ sub] at loss
    have add (a b : CVec) : along (direction (u t) k) (a+b) =
        along (direction (u t) k) a + along (direction (u t) k) b := by simp [along, inner_add_right]
    rw [add] at loss
    change (1-η) * component u k t r ≤
      along (direction (u t) k) (SupplyLabels.total (u r) k A) + _
    linarith only [pass.2,cost,loss]
  have none : A = ∅ := eq_empty_of_forall_notMem fun _ h => pass h.2.1.2.1
  unfold A at none
  rw [if_neg (fun h => pass h.2), mul_zero, none]
  simpa [SupplyLabels.total, along] using
    mul_nonneg (show 0 ≤ weight (length k) t r from (Real.exp_pos _).le)
      (d_nonneg (u r) (interior T s t r) k)

/-- Only pairs for which both orders lie in T are removed. The charge
uses T itself, even if T treats two orders differently on a tie. -/
theorem bound (arc : Arc u f s t) (st : s ≤ t) (hM : 0 ≤ M)
    (mem : k ∈ marked u s θ η M depth t)
    (mt : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ T r k}) :
    (1-η) * receipt u s θ η M depth t k ≤
      signed u (remaining (mask u s θ η M depth t) T) s t k + received u T s t k := by
  cases depth with
  | zero =>
    have nn : 0 ≤ received u T s t k :=
      intervalIntegral.integral_nonneg st fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (d_nonneg ..)
    simpa [receipt, signed, remaining, mask, RelayMotion.interior, SupplyLabels.total,
      along, paid] using nn
  | succ j =>
    let P := marked u s θ η M j
    let Q := stage u s θ η M P (RelayRank.cap (length k) - 1)
    have po : OpenDates s t P := marked_open arc hM θ η j
    have qo : OpenDates s t Q := stage_open arc hM po θ η _
    have eq : receipt u s θ η M (j+1) t k = ∫ r in s..t, integrand u s η M P Q k t r :=
      ResidueEligible.heatReceipt_eq st
    have ia := (RelayMarks.integrable arc po qo η M k ⟨st,le_rfl⟩).intervalIntegrable
      (a := s) (b := t)
    have ms := ResidueEligible.measurable arc hM θ η (j+1)
    have ib := integrable arc st (measurable ms mt) k
    have ic := (source_integrable arc st mt k).continuousOn_mul
      ((RelayKernel.continuous (length k) t).continuousOn (s := uIcc s t))
    rw [eq, ← intervalIntegral.integral_const_mul, signed, received, paid, paid,
      ← intervalIntegral.integral_add ib ic]
    exact intervalIntegral.integral_mono_on_of_le_Ioo st (ia.const_mul _) (ib.add ic)
      (fun _ hr => step T mem hr)

/-- A sufficiently small bill for T leaves strictly positive signed
supply on the surviving pairs in the original receiving direction. -/
theorem positive (arc : Arc u f s t) (st : s ≤ t) (hM : 0 ≤ M)
    (mem : k ∈ marked u s θ η M depth t)
    (mt : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ T r k})
    (hδ : δ < 1-η) (cheap : received u T s t k < δ * receipt u s θ η M depth t k) :
    0 < signed u (remaining (mask u s θ η M depth t) T) s t k := by
  have nn : 0 ≤ receipt u s θ η M depth t k := by
    cases depth with
    | zero => exact le_rfl
    | succ j => exact integral_nonneg (integrand_nonneg hM)
  exact sub_pos.mpr (cheap.trans_le (mul_le_mul_of_nonneg_right hδ.le nn)) |>.trans_le
    (sub_le_iff_le_add.mpr (bound arc st hM mem mt))

end
end APulso.ResidueRemainder
