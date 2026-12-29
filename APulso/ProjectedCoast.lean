import APulso.CyclicCoast
import APulso.CyclicSheets
import APulso.ParallelRows

/-! The limit of the cyclic projections coasts by heat alone.
It gives one fixed retained row distinguishing the actual coasts
for every sufficiently large order parameter. -/

namespace APulso.ProjectedCoast
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.PeriodicStability
open Toromi.SuccessorProcedure Toromi.Lifetime Toromi.LocalH3 Set Filter
open SheetReturn CyclicSheets
noncomputable section

private def drift (a : State) (t : ℝ) : State :=
  Primitive.decode (MildRestart.freeState t (Primitive.encode a))

private theorem drift_val (a : State) (t : ℝ) (k : Lattice) :
    (drift a t).val k = heatFactor t k • a.val k := by
  change (length k ^ 5)⁻¹ • (heatFactor t k • (Primitive.encode a).val k) = _
  rw [smul_comm]
  exact congrArg (heatFactor t k • ·) (Primitive.read_encode a k)

private theorem drift_zero (a : State) : drift a 0 = a := by
  apply Subtype.ext
  funext k
  simp [drift_val, heatFactor]

variable {j : Lattice} {t : ℝ}

private theorem path (hj : j ≠ 0) (u : State) (T : ℝ) :
    ForcedOn (drift (kept (parallel j) u)) (fun _ _ => 0) (fun _ => 0) T := by
  let a := kept (parallel j) u
  refine ⟨?_, continuousOn_const, fun _ _ => le_rfl, ?_, fun _ _ _ => by simp [negativeRow]⟩
  · apply Primitive.continuous3
    simp only [drift, Primitive.decode_hilbert5]
    exact (heatMap_continuous _).continuousOn
  intro s hs k
  have support (p) (off : p ∉ parallel j) : (drift a s).val p = 0 := by
    simp [drift_val, a, off]
  rw [vectorField, ParallelRows.silent hj _ support k, one_smul, add_zero, add_zero,
    PeriodicStability.laplacian]
  let c := -(length k)^2
  have eq (w : ℝ) (hw : s ≤ w) : (drift a w).val k = Real.exp (c*w) • a.val k := by
    rw [drift_val, heatFactor, max_eq_left (hs.1.trans hw), show -w * length k^2 = c*w by
      unfold c; ring]
  apply HasDerivWithinAt.congr_of_mem _ (fun w h => eq w h) self_mem_Ici
  rw [eq s le_rfl, ← mul_smul]
  exact ((((hasDerivAt_id' s).const_mul c).exp.smul_const (a.val k)).hasDerivWithinAt).congr_deriv
    (by rw [mul_one, mul_comm])

theorem shear (hj : j ≠ 0) (u : State) (ht : 0 ≤ t) :
    t ∈ (flowPrefix (kept (parallel j) u)).attained ∧
    ∀ k, (PeriodicIVP.flow.value (kept (parallel j) u) t).val k =
      Real.exp (-length k ^ 2 * t) • (kept (parallel j) u).val k := by
  obtain ⟨live, eq, _⟩ := (path hj u t).identify ht
  rw [drift_zero] at live eq
  refine ⟨live, fun k => ?_⟩
  rw [eq, drift_val, heatFactor, max_eq_left ht, neg_mul, neg_mul, mul_comm t]

theorem positive (hj : j ≠ 0) (u : State) : 0 < observable (kept (parallel j) u) := by
  apply (observable_pos_iff_global _).mpr
  cases life : PeriodicIVP.flow.limit (kept (parallel j) u) with
  | none => rfl
  | some m =>
    have pos := PeriodicIVP.flow.positive (kept (parallel j) u) m life
    exact (lt_irrefl m ((shear hj u pos.le).1.2 m life)).elim

theorem retained (hj : j ≠ 0) (u : State) (ht : 0 ≤ t) :
    (PeriodicIVP.flow.value (kept (parallel j) u) t).val j =
      Real.exp (-length j ^ 2 * t) • u.val j := by
  have mem : j ∈ parallel j := by simp [mem_parallel, ThinPlane.cross, mul_comm]
  rw [(shear hj u ht).2, kept_row, if_pos mem]

/-- A threshold in terms of the reference discount. The retained
row has the same error bound for every future date. -/
theorem error (hj : j ≠ 0) (u : State) {N : ℕ} (hN : 0 < N)
    (small : 3 * (length j * wiener u.val / N) < observable (kept (parallel j) u)) :
    0 < observable (kept (H j N) u) ∧ ∀ t : ℝ, 0 ≤ t →
      ‖(PeriodicIVP.flow.value (kept (H j N) u) t).val j -
        Real.exp (-length j ^ 2 * t) • u.val j‖ ≤
        length j * ((length j * wiener u.val / N) / observable (kept (parallel j) u)) := by
  have le := minusOne_bound j u hN
  have close := (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 3)).trans_lt small
  refine ⟨CyclicCoast.positive close, fun t ht => ?_⟩
  rw [← retained hj u ht]
  exact (CyclicCoast.row_bound close ht j).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right le (positive hj u).le) (norm_nonneg _))

/-- A single nonzero rate group suffices. Both the retained row
and the direction of the cyclic projections are fixed before N. -/
theorem separates {u : State} {k : Lattice} {ρ : ℝ} (active : Diameters.grouped u k ρ ≠ 0) :
    ∃ j : Lattice, j ≠ 0 ∧ ∀ᶠ N : ℕ in atTop, 0 < observable (kept (H j N) u) ∧
      ∀ᶠ r in codiscreteWithin (Ioi 0 ∩ (flowPrefix u).attained),
        (PeriodicIVP.flow.value u r).val j ≠
          (PeriodicIVP.flow.value (kept (H j N) u) r).val j :=
  CyclicCoast.separates active (fun j => kept (parallel j) u) (fun j N => kept (H j N) u)
    (fun _ hj => positive hj u) (fun _ hj _ hr => retained hj u hr.le)
    (fun j _ => minusOne_tendsto j u)

end
end APulso.ProjectedCoast
