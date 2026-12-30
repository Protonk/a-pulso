import APulso.CutRepeat

/-! Compare the signed input and output at each individual key of
a middle layer. The discrepancy in the sum of the smaller readings
is itself a signed transfer across a cut within that layer. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Finset MeasureTheory
open scoped Topology
noncomputable section

/-- Signed transfer over the same interval for all rows. -/
def signed (u : ℝ → State) (r T : ℝ) (F G : Finset Lattice) :=
  ∫ t in r..T, between (u t) F G

/-- Take the lesser of the two readings after integration. -/
def lesser (u : ℝ → State) (r T : ℝ) (L M R : Finset Lattice) :=
  ∑ p ∈ M, min (signed u r T L {p}) (signed u r T {p} R)

/-- The keys at which the reading to the right is the smaller
one, with ties included. -/
def side (u : ℝ → State) (r T : ℝ) (L M R : Finset Lattice) :=
  M.filter fun p => signed u r T {p} R ≤ signed u r T L {p}

variable {u g : ℝ → State} {s T r a b c : ℝ}

theorem signed_sources (h : Run u g s T) (hr : r ∈ Set.Ico s T) (F G : Finset Lattice) :
    ∑ p ∈ F, signed u r T {p} G = signed u r T F G := by
  have each (p) (_ : p ∈ F) := between_integrable h hr {p} G
  unfold signed
  rw [← intervalIntegral.integral_finsetSum each]
  simp only [between, sum_singleton]
  exact congrArg (fun f : ℝ → ℝ => ∫ t in r..T, f t) (funext fun _ => sum_comm)

theorem signed_targets (h : Run u g s T) (hr : r ∈ Set.Ico s T) (F G : Finset Lattice) :
    ∑ p ∈ G, signed u r T F {p} = signed u r T F G := by
  have each (p) (_ : p ∈ G) := between_integrable h hr F {p}
  unfold signed
  rw [← intervalIntegral.integral_finsetSum each]
  simp only [between, sum_singleton]

private theorem lesser_eq (h : Run u g s T) (hr : r ∈ Set.Ico s T) (L M R : Finset Lattice) :
    let P := side u r T L M R
    lesser u r T L M R = signed u r T L (M \ P) + signed u r T P R := by
  intro P
  have sub : P ⊆ M := filter_subset _ _
  rw [lesser, ← sum_sdiff sub, ← signed_targets h hr, ← signed_sources h hr]
  congr 1
  · refine sum_congr rfl fun p hp => min_eq_left ?_
    by_contra! lt
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,lt.le⟩)
  exact sum_congr rfl fun p hp => min_eq_right (mem_filter.mp hp).2

/-- Insert the chosen side of the middle layer into the preceding
cut. The two subtracted rectangles each skip one complete layer. -/
theorem middle_identity (h : Run u g s T) (hr : r ∈ Set.Ico s T)
    {A B C D : Finset Lattice} (ab : A ⊆ B) (bc : B ⊆ C) (cd : C ⊆ D) :
    let L := B \ A
    let M := C \ B
    let R := D \ C
    let P := side u r T L M R
    lesser u r T L M R + signed u r T P (M \ P) =
      signed u r T (B ∪ P) D - signed u r T B R - signed u r T A (M \ P) := by
  intro L M R P
  let K := B ∪ P
  let Z := M \ P
  have sub : P ⊆ C \ B := filter_subset _ _
  have dis : Disjoint B P := Disjoint.mono_right sub disjoint_sdiff
  have kc : K ⊆ C := union_subset bc (sub.trans sdiff_subset)
  have split (X) : signed u r T K X = signed u r T B X + signed u r T P X := by
    unfold K
    rw [← signed_sources h hr, sum_union dis, signed_sources h hr, signed_sources h hr]
  have left : signed u r T L Z = signed u r T B Z - signed u r T A Z := by
    unfold L
    rw [← signed_sources h hr, sum_sdiff_eq_sub ab, signed_sources h hr, signed_sources h hr]
  have close : signed u r T K C = signed u r T K Z := by
    have eq : Z = C \ K := by
      ext p
      simp only [Z,M,K,Finset.mem_sdiff,Finset.mem_union,not_or,and_assoc]
    rw [eq]
    unfold signed
    simp_rw [← cancel _ kc]
  have right : signed u r T K R = signed u r T K D - signed u r T K C := by
    unfold R
    rw [← signed_targets h hr, sum_sdiff_eq_sub cd, signed_targets h hr, signed_targets h hr]
  rw [lesser_eq h hr]
  change signed u r T L Z + signed u r T P R + signed u r T P Z =
    signed u r T K D - signed u r T B R - signed u r T A Z
  linarith only [left, right, close, split R, split Z]

/-- The source cut may itself vary between the current cut and
any larger cut whose omitted rows are paid by one common factor. -/
theorem signed_exhaust (h : Run u g s T) (hr : r ∈ Set.Ico s T) (hc : 0 ≤ c)
    {K D : Finset Lattice → Finset Lattice} (sub : ∀ F, F ⊆ K F)
    (ok : ∀ F, Covers c (K F) (D F)) :
    Tendsto (fun F => signed u r T (K F) (D F)) atTop (𝓝 (TerminalMass.gap u g s T)) := by
  have grow : Tendsto K atTop atTop := tendsto_atTop_mono sub tendsto_id
  have err := vanish h hr hc (fun v F => out v (K F) - between v (K F) (D F))
    (fun F => (integrable h hr (K F)).sub (between_integrable h hr (K F) (D F)))
    (fun v F => (miss v hc (ok F)).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (sum_le_sum_of_subset_of_nonneg (sub F) fun q _ _ => price_nn _ q)) hc))
  have lim := ((restart h hr).comp grow).sub err
  rw [sub_zero] at lim
  refine lim.congr' (Eventually.of_forall fun F => ?_)
  simp only [Function.comp_apply, signed, intervalIntegral.integral_sub (integrable h hr _)
    (between_integrable h hr _ _), sub_sub_cancel]

/-- The same fixed interval is used for the three consecutive
layers. The sum of the lesser signed readings and a single signed
transfer within the middle layer tends to the terminal gap. -/
theorem middle (h : Run u g s T) (hr : r ∈ Set.Ico s T)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun F =>
      let L := layer a F
      let M := layer b (advance a F)
      let R := layer c (advance b (advance a F))
      let P := side u r T L M R
      lesser u r T L M R + signed u r T P (M \ P))
      atTop (𝓝 (TerminalMass.gap u g s T)) := by
  let B := advance a
  let C := fun F => advance b (B F)
  let D := fun F => advance c (C F)
  let M := fun F => layer b (B F)
  let P := fun F => side u r T (layer a F) (M F) (layer c (C F))
  let K := fun F => B F ∪ P F
  have ab (F) : F ⊆ B F := (covers ha F).1
  have bc (F) : B F ⊆ C F := (covers hb (B F)).1
  have sub (F) : F ⊆ K F := (ab F).trans subset_union_left
  have ok (F) : Covers c⁻¹ (K F) (D F) := by
    have kc : K F ⊆ C F := union_subset (bc F)
      ((show P F ⊆ M F from filter_subset _ _).trans sdiff_subset)
    refine ⟨kc.trans (covers hc (C F)).1,fun q hq => ?_⟩
    exact (Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_card kc))).trans
      ((covers hc (C F)).2 q hq)
  have outer := signed_exhaust h hr (by positivity) sub ok
  have right := (beyond h hr hb (G := fun X => layer c (advance b X))
    (fun _ => disjoint_sdiff)).comp (advance_atTop a)
  have left := beyond h hr ha (G := fun F => M F \ P F)
    (fun _ => Disjoint.mono_right sdiff_subset disjoint_sdiff)
  have lim := (outer.sub right).sub left
  rw [sub_zero,sub_zero] at lim
  exact lim.congr' (Eventually.of_forall fun F =>
    (middle_identity h hr (ab F) (bc F) (covers hc (C F)).1).symm)

private theorem difference_eq (h : Run u g s T) (hr : r ∈ Set.Ico s T)
    (L M R : Finset Lattice) :
    2 * lesser u r T L M R +
      (∑ p ∈ M, |signed u r T L {p} - signed u r T {p} R|) =
        signed u r T L M + signed u r T M R := by
  rw [← signed_targets h hr, ← signed_sources h hr M R, lesser, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rcases le_total (signed u r T L {p}) (signed u r T {p} R) with le|le
  · rw [min_eq_left le,abs_of_nonpos (sub_nonpos.mpr le)]
    ring
  rw [min_eq_right le,abs_of_nonneg (sub_nonneg.mpr le)]
  ring

/-- Twice the signed internal transfer accounts asymptotically for
the entire sum of absolute differences between the signed readings.
Only the difference of two completed integrals is put in absolute value. -/
theorem middle_difference (h : Run u g s T) (hr : r ∈ Set.Ico s T)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun F =>
      let L := layer a F
      let M := layer b (advance a F)
      let R := layer c (advance b (advance a F))
      let P := side u r T L M R
      2 * signed u r T P (M \ P) -
        ∑ p ∈ M, |signed u r T L {p} - signed u r T {p} R|)
      atTop (𝓝 0) := by
  have both := (step_two h hr ha hb).add ((step_two h hr hb hc).comp (advance_atTop a))
  have lim := ((middle h hr ha hb hc).const_mul 2).sub both
  rw [two_mul,sub_self] at lim
  refine lim.congr' (Eventually.of_forall fun F => ?_)
  let L := layer a F
  let M := layer b (advance a F)
  let R := layer c (advance b (advance a F))
  let P := side u r T L M R
  change 2 * (lesser u r T L M R + signed u r T P (M \ P)) -
      (signed u r T L M + signed u r T M R) =
    2 * signed u r T P (M \ P) -
      ∑ p ∈ M, |signed u r T L {p} - signed u r T {p} R|
  rw [← difference_eq h hr]
  ring

end
end APulso.CutFlow
