import APulso.CutReturn

/-! Iterate one geometric enlargement from a sufficiently large cut.
Fix the starting date before choosing the first cut. A positive
threshold forces growth, and the successive layers are disjoint. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Finset MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r a δ : ℝ}

private theorem exhaust (ha : 0 < a) {F : ℕ → Finset Lattice}
    (next : ∀ i, F (i+1) = advance a (F i)) (strict : StrictMono F) :
    Tendsto F atTop atTop := by
  have size (i : ℕ) : i ≤ (F i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (card_lt_card (strict (Nat.lt_succ_self i))))
  apply tendsto_atTop.mpr
  intro G
  suffices ∀ᶠ i in atTop, ∀ p ∈ G, p ∈ F i by exact this
  apply (eventually_all_finset G).mpr
  intro p _
  obtain ⟨N,hN⟩ := exists_nat_gt ((a⁻¹ * length p)^2)
  filter_upwards [eventually_ge_atTop (N+1)] with i hi
  apply strict.monotone hi
  rw [next]
  by_contra off
  have low := (covers ha (F N)).2 p off
  have bound := pow_le_pow_left₀ (Real.sqrt_nonneg _) low 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at bound
  exact (not_lt.mpr bound) (hN.trans_le (Nat.cast_le.mpr (size N)))

private theorem apart {F : ℕ → Finset Lattice}
    (next : ∀ i, F (i+1) = advance a (F i)) (mono : Monotone F) :
    Pairwise (fun i j => Disjoint (layer a (F i)) (layer a (F j))) := by
  have ordered {i j : ℕ} (lt : i < j) : Disjoint (layer a (F i)) (layer a (F j)) := by
    have sub : layer a (F i) ⊆ F (i+1) := by rw [next]; exact sdiff_subset
    exact Disjoint.mono_left (sub.trans (mono lt)) disjoint_sdiff
  intro i j ne
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact ordered ij
  exact (ordered ji).symm

/-- From any prescribed finite seed, one sequence of cuts suffices
for all the successive transfers. Its starting date, multiplier and
threshold are the same throughout. -/
theorem repeated (h : Run u g s T) (hr : r ∈ Set.Ico s T) (ha : 0 < a)
    (hd : 0 ≤ δ) (lo : δ < TerminalMass.gap u g s T) (P : Finset Lattice) :
    ∃ F : ℕ → Finset Lattice, P ⊆ F 0 ∧ (∀ i, F (i+1) = advance a (F i)) ∧
      StrictMono F ∧ Tendsto F atTop atTop ∧
      Pairwise (fun i j => Disjoint (layer a (F i)) (layer a (F j))) ∧
      (∀ i, δ < ∫ t in r..T, between (u t) (layer a (F i)) (layer a (F (i+1)))) ∧
      Tendsto (fun i => ∫ t in r..T, between (u t) (layer a (F i)) (layer a (F (i+1))))
        atTop (𝓝 (TerminalMass.gap u g s T)) := by
  have limit := step h hr ha
  obtain ⟨Q,ok⟩ := eventually_atTop.mp (limit.eventually (lt_mem_nhds lo))
  let F : ℕ → Finset Lattice := Nat.rec (P ∪ Q) fun _ H => advance a H
  have next (i) : F (i+1) = advance a (F i) := rfl
  have mono : Monotone F := monotone_nat_of_le_succ (fun i => (covers ha (F i)).1)
  have transfer (i : ℕ) :
      δ < ∫ t in r..T, between (u t) (layer a (F i)) (layer a (F (i+1))) := by
    rw [next]
    exact ok (F i) ((show Q ⊆ F 0 from subset_union_right).trans (mono (Nat.zero_le _)))
  have strict : StrictMono F := by
    apply strictMono_nat_of_lt_succ
    intro i
    refine lt_of_le_of_ne (mono (Nat.le_succ _)) fun e => ?_
    have empty : layer a (F i) = ∅ := by rw [layer, ← next, ← e]; simp
    have pos := hd.trans_lt (transfer i)
    simp [empty,between] at pos
  have big := exhaust ha next strict
  refine ⟨F,subset_union_left,next,strict,big,apart next mono,transfer,?_⟩
  exact limit.comp big

/-- Even if the destinations are chosen anew, the signed transfer
from a cut to rows beyond its enlargement tends to zero. -/
theorem beyond (h : Run u g s T) (hr : r ∈ Set.Ico s T) (ha : 0 < a)
    {G : Finset Lattice → Finset Lattice} (off : ∀ F, Disjoint (advance a F) (G F)) :
    Tendsto (fun F => ∫ t in r..T, between (u t) F (G F)) atTop (𝓝 0) := by
  let H (F : Finset Lattice) := advance a F ∪ G F
  have ok (F) : Covers a⁻¹ F (H F) :=
    ⟨(covers ha F).1.trans subset_union_left,
      fun q hq => (covers ha F).2 q (fun mem => hq (mem_union_left _ mem))⟩
  have lim := (finite h hr (by positivity) ok).sub (finite h hr (by positivity) (covers ha))
  rw [sub_self] at lim
  refine lim.congr' (Eventually.of_forall fun F => ?_)
  have eq (t) : between (u t) F (H F) =
      between (u t) F (advance a F) + between (u t) F (G F) :=
    sum_union (off F)
  simp_rw [eq, intervalIntegral.integral_add (between_integrable h hr _ _)
    (between_integrable h hr _ _), add_sub_cancel_left]

/-- One or more complete layers may be skipped in the destination
selection. The whole signed transfer that skips them tends to zero. -/
theorem skip (h : Run u g s T) (hr : r ∈ Set.Ico s T) (ha : 0 < a)
    {G : Finset Lattice → Finset Lattice} (off : ∀ F, Disjoint (advance a F) (G F)) :
    Tendsto (fun F => ∫ t in r..T, between (u t) (layer a F) (G (advance a F)))
      atTop (𝓝 0) := by
  have old (F) : Disjoint (advance a F) (G (advance a F)) :=
    Disjoint.mono_left (covers ha _).1 (off _)
  have lim := ((beyond h hr ha off).comp (advance_atTop a)).sub
    (beyond h hr ha (G := fun F => G (advance a F)) old)
  rw [sub_zero] at lim
  refine lim.congr' (Eventually.of_forall fun F => ?_)
  have eq (t) : between (u t) (layer a F) (G (advance a F)) =
      between (u t) (advance a F) (G (advance a F)) - between (u t) F (G (advance a F)) := by
    simp only [between,layer,sum_sdiff_eq_sub (covers ha F).1,sum_sub_distrib]
  simp_rw [eq, intervalIntegral.integral_sub (between_integrable h hr _ _)
    (between_integrable h hr _ _)]
  rfl

/-- A starting date picked after fixing the rectangle can leave
arbitrarily little signed transfer in it. -/
theorem late_start (h : Run u g s T) (F G : Finset Lattice) :
    Tendsto (fun r => ∫ t in r..T, between (u t) F G) (𝓝[<] T) (𝓝 0) := by
  have integrable := between_integrable h ⟨le_rfl,h.lt⟩ F G
  have c := intervalIntegral.continuousOn_primitive_interval' integrable Set.right_mem_uIcc
  rw [Set.uIcc_of_le h.lt.le] at c
  have lim := (c T (Set.right_mem_Icc.mpr h.lt.le)).mono_left
    (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT h.lt))
  simpa only [intervalIntegral.integral_same,neg_zero,← intervalIntegral.integral_symm T] using lim.neg

end
end APulso.CutFlow
