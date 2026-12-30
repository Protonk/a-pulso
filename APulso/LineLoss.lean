import APulso.LineWork
import APulso.RelayCost

/-! Integrate the energy lost by a fixed finite selection of rows
on an attained interval. The estimate uses only the net outward
nonlinear work and allows any sign for its bounding constant. -/

namespace APulso.LineWork
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Finset Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r t K : ℝ}

private def decline (v w : State) (p : Lattice) : ℝ :=
  -(2 * inner ℝ (v.val p) (vectorField 1 v.val p + w.val p))

private theorem row (v w : State) (p : Lattice) :
    decline v w p ≤ 2 * profile 1 v.val p ^ 2 - work v p + ‖v.val p‖ ^ 2 + ‖w.val p‖ ^ 2 := by
  have sq := sq_nonneg ‖v.val p + w.val p‖
  rw [norm_add_sq_real] at sq
  simp only [decline, vectorField, one_smul, PeriodicStability.laplacian, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, profile, pow_one, work]
  linarith only [sq]

private theorem rate (v w : State) (F : Finset Lattice)
    (bound : -(∑ p ∈ F, work v p) ≤ K * Brocot.slopeSize v) :
    (∑ p ∈ F, decline v w p) ≤ (2+K) * Brocot.slopeSize v + energy v + energy w := by
  have e (x : State) : (∑ p ∈ F, ‖x.val p‖^2) ≤ energy x :=
    ((LineSupply.energy_sum x).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq
      (LineSupply.energy_sum x).tsum_eq
  have a := Brocot.squares v 1 (by decide)
  have d : (∑ p ∈ F, profile 1 v.val p ^ 2) ≤ Brocot.slopeSize v :=
    (a.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq a.tsum_eq
  apply (sum_le_sum (fun p _ => row v w p)).trans
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  exact add_le_add (add_le_add (by linarith only [d, bound]) (e v)) (e w)

private theorem amount (arc : Arc u (fun q => (g q).val) r t) (le : r ≤ t)
    (cg : ContinuousOn (fun q => hilbert3 (g q)) (Icc r t)) (p : Lattice) :
    IntervalIntegrable (fun q => decline (u q) (g q) p) volume r t ∧
      (∫ q in r..t, decline (u q) (g q) p) = ‖(u r).val p‖^2 - ‖(u t).val p‖^2 := by
  have c := OutputMass.row_cont arc.regular p
  have d : ContinuousOn (fun q => vectorField 1 (u q).val p + (g q).val p) (Icc r t) := by
    simp only [vectorField, one_smul, PeriodicStability.laplacian]
    exact ((c.const_smul (-(length p)^2 : ℝ)).add
      (PairDuhamel.nonlinear_cont arc p)).add (OutputMass.row_cont cg p)
  have ci : IntervalIntegrable (fun q => decline (u q) (g q) p) volume r t :=
    (((c.inner (𝕜 := ℝ) d).const_mul 2).neg).intervalIntegrable_of_Icc le
  have der (q : ℝ) (hq : q ∈ Ioo r t) :
      HasDerivWithinAt (fun y => -‖(u y).val p‖ ^ 2) (decline (u q) (g q) p) (Ioi q) q :=
    (arc.equation q ⟨hq.1.le,hq.2⟩ p).norm_sq.neg.Ioi_of_Ici
  refine ⟨ci, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le le (c.norm.pow 2).neg der ci]
  exact neg_sub_neg _ _

theorem loss (h : Run u g s T) {r t K : ℝ} (hr : r ∈ Ico s T) (ht : t ∈ Ico s T)
    (le : r ≤ t) (F : Finset Lattice)
    (bound : ∀ q ∈ Icc r t, -(∑ p ∈ F, work (u q) p) ≤ K * Brocot.slopeSize (u q)) :
    (∑ p ∈ F, ‖(u r).val p‖^2) - (∑ p ∈ F, ‖(u t).val p‖^2) ≤
      ∫ q in r..t, ((2+K) * Brocot.slopeSize (u q) + energy (u q) + energy (g q)) := by
  have arc := (h.arc t ht).restrict hr.1 le_rfl
  have cg := h.force3.mono (Icc_subset_Icc hr.1 ht.2.le)
  let f (p : Lattice) (q : ℝ) := decline (u q) (g q) p
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume r t := (amount arc le cg p).1
  have left : IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume r t := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have right := (((arc.slope_cont.const_mul (2+K)).add (RelayLate.energy_cont arc)).add
    (RelayCost.energy_cont cg)).intervalIntegrable_of_Icc (μ := volume) le
  apply le_trans _ (intervalIntegral.integral_mono_on le left right
    (fun q hq => rate _ _ F (bound q hq)))
  rw [intervalIntegral.integral_finsetSum each, ← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl (fun p _ => (amount arc le cg p).2.symm))

end
end APulso.LineWork
