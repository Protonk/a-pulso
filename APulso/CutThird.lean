import APulso.CutReturn

/-! Localize the transporting input as well as the two endpoints.
No order in time is assigned to the comparisons. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Brocot Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section

variable {u g : ℝ → State} {s T r a : ℝ} {p q : Lattice} {F : Finset Lattice}

private theorem small (hp : p ∈ layer a F) : length p < a * Real.sqrt F.card := by
  obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp hp
  exact (mem_filter.mp ((mem_union.mp mem).resolve_left off)).2

/-- Use half the distance for the second enlargement. This leaves
room for the transporting input within the ordinary enlargement. -/
theorem third (ha : 0 < a) (hp : p ∈ layer a F)
    (hq : q ∈ layer (a/2) (advance a F)) (fresh : q-p ∉ F) :
    q ∈ layer a (advance a F) ∧ q-p ∈ layer a F ∪ layer a (advance a F) := by
  let G := advance a F
  have sep := (covers ha F).2 q (Finset.mem_sdiff.mp hq).2
  rw [le_inv_mul_iff₀ ha] at sep
  have v : vector (q-p) = vector q - vector p := by
    ext i
    fin_cases i <;> simp [vector]
  have tri : length (q-p) ≤ length q + length p := by
    rw [length,v]
    exact norm_sub_le ..
  have cap (z : Lattice) (hz : length z < a * Real.sqrt G.card) : z ∈ advance a G := by
    by_contra off
    exact hz.not_ge ((le_inv_mul_iff₀ ha).mp ((covers ha G).2 z off))
  have high : length q < a/2 * Real.sqrt G.card := small hq
  have low := (small hp).trans_le sep
  refine ⟨Finset.mem_sdiff.mpr ⟨cap q (by linarith [show 0 ≤ length q from norm_nonneg _]), (Finset.mem_sdiff.mp hq).2⟩,?_⟩
  by_cases h : q-p ∈ G
  · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,fresh⟩)
  · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨cap (q-p) (by linarith),h⟩)

def old (a : ℝ) (F : Finset Lattice) (q : Lattice) :=
  (layer a F).filter fun p => q-p ∈ F

theorem old_card (a : ℝ) (F : Finset Lattice) (q : Lattice) :
    (old a F q).card ≤ F.card := by
  apply card_le_card_of_injOn (fun p => q-p)
  · exact fun _ hp => (mem_filter.mp hp).2
  · exact fun _ _ _ _ eq => sub_right_inj.mp eq

def removed (v : State) (a : ℝ) (F : Finset Lattice) :=
  ∑ q ∈ layer (a/2) (advance a F), ∑ p ∈ old a F q, edge v p q

theorem removed_bound (v : State) (ha : 0 < a) (F : Finset Lattice) :
    |removed v a F| ≤ a⁻¹ * ((1 + energy v)*slopeSize v - ∑ q ∈ F, price v q) := by
  let H := layer (a/2) (advance a F)
  have dis : Disjoint F H := Disjoint.mono_left (covers ha F).1 disjoint_sdiff
  have bound (q) (hq : q ∈ H) : |∑ p ∈ old a F q, edge v p q| ≤ a⁻¹ * price v q := by
    have size := (covers ha F).2 q (Finset.mem_sdiff.mp hq).2
    exact (abs_sum_le_sum_abs ..).trans (pay v q (by positivity) (le_trans
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (old_card a F q))) size))
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum bound).trans ?_)
  rw [← mul_sum]
  have cost := ((total v).summable.sum_le_tsum (F ∪ H)
    (fun q _ => price_nn v q)).trans_eq (total v).tsum_eq
  rw [sum_union dis] at cost
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr cost) (by positivity)

def kept (v : State) (a : ℝ) (F : Finset Lattice) :=
  ∑ q ∈ layer (a/2) (advance a F),
    ∑ p ∈ (layer a F).filter (fun p => q-p ∉ F), edge v p q

theorem removed_integrable (h : Run u g s T) (hr : r ∈ Set.Ico s T)
    (a : ℝ) (F : Finset Lattice) :
    IntervalIntegrable (fun t => removed (u t) a F) volume r T := by
  have A := IntervalIntegrable.sum (layer (a/2) (advance a F))
    (fun q _ => between_integrable h hr (old a F q) {q})
  convert A using 1 <;> try rfl
  funext t
  simp only [removed,between,Finset.sum_apply,sum_singleton]

theorem split_third (v : State) (a : ℝ) (F : Finset Lattice) :
    between v (layer a F) (layer (a/2) (advance a F)) - removed v a F = kept v a F := by
  rw [between,removed,kept,← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  rw [old,sub_eq_iff_eq_add',sum_filter_add_sum_filter_not]

/-- The same gap with all three keys in the two successive layers. -/
theorem confined (h : Run u g s T) (hr : r ∈ Set.Ico s T) (ha : 0 < a) :
    Tendsto (fun F => ∫ t in r..T, kept (u t) a F) atTop (𝓝 (TerminalMass.gap u g s T)) := by
  have err := vanish h hr (inv_nonneg.mpr ha.le) (fun v => removed v a)
    (removed_integrable h hr a) (fun v => removed_bound v ha)
  have lim := (step_two h hr ha (half_pos ha)).sub err
  rw [sub_zero] at lim
  refine lim.congr' (Eventually.of_forall fun F => ?_)
  simp_rw [← split_third,intervalIntegral.integral_sub (between_integrable h hr _ _)
    (removed_integrable h hr a F)]

end
end APulso.CutFlow
