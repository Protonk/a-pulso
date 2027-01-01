import APulso.CutMatchedMeasure

/-! Measure the earlier receipt and later loss of a single row
on disjoint ranges of its squared amplitude at the split date. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open scoped InnerProductSpace
noncomputable section

/-- Count simultaneous nonlinear receipt and growth only if the
row has already gained and grown since the fixed start r. -/
def receiving (u g : ℝ → State) (r t : ℝ) (p : Lattice) : ℝ :=
  if 0 < gain u r t p ∧ 0 < ‖(u t).val p‖^2 - ‖(u r).val p‖^2 then
    max (min (LineWork.work (u t) p) (rowRate u g t p)) 0
  else 0

/-- The earlier observation q uses the height at the split t. -/
def lowerStrip (u g : ℝ → State) (r t σ : ℝ) (p : Lattice) (q : ℝ) : ℝ :=
  if σ*‖(u t).val p‖^2/4 < ‖(u q).val p‖^2 ∧ ‖(u q).val p‖^2 < σ*‖(u t).val p‖^2/2 then
    receiving u g r q p
  else 0

/-- The later observation q is strictly above the earlier strip. -/
def upperStrip (u g : ℝ → State) (r t σ : ℝ) (p : Lattice) (q : ℝ) : ℝ :=
  if σ*‖(u t).val p‖^2 < ‖(u q).val p‖^2 ∧ ‖(u q).val p‖^2 < ‖(u t).val p‖^2 then
    matched u g r q p
  else 0

/-- Absolute work of the prescribed force on this row. -/
def rowError (u g : ℝ → State) (r T : ℝ) (p : Lattice) : ℝ :=
  ∫ q in r..T, |2 * inner ℝ ((u q).val p) ((g q).val p)|

theorem receiving_pos (u g : ℝ → State) (r t : ℝ) (p : Lattice) :
    0 < receiving u g r t p ↔ 0 < gain u r t p ∧ ‖(u r).val p‖^2 < ‖(u t).val p‖^2 ∧
      0 < LineWork.work (u t) p ∧ 0 < rowRate u g t p := by
  unfold receiving
  split
  · rename_i ok
    simp [ok.1,sub_pos.mp ok.2]
  · rename_i miss
    rw [← and_assoc]
    exact iff_of_false (lt_irrefl _) (fun h => miss ⟨h.1.1,sub_pos.mpr h.1.2⟩)

end
end APulso.CutFlow
