import APulso.Arc
import Toromi.LifetimeComparisonApproximation

/-! Subtracting the accumulated input cancels the forcing in the
coefficient equation. The remaining error is the change in the
unforced vector field over an increment of the primitive. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set
noncomputable section

variable {v P : ℝ → State} {f : ℝ → Coeffs} {L U H F M h c s t : ℝ}

private theorem mass_nonneg (u : Coeffs) : 0 ≤ wiener u :=
  tsum_nonneg (fun _ => norm_nonneg _)

/-- Use the uncorrected path as the reference in the vector field
estimate. In the quadratic term only one factor needs the full cell
length. The other is bounded by the time horizon. -/
theorem offset_price (data : Input f P H F) (mass : wiener (v t).val ≤ M)
    (hc : 0 ≤ c) (hct : c ≤ t) (ht : t ≤ H) (short : t-c ≤ h)
    (S : Finset Sobolev.Lattice) :
    (∑ k ∈ S, negativeRow (vectorField 1 (v t).val - vectorField 1 (offset v P c t).val) k) ≤
      cellRate H F M * h := by
  let d := (P t).val - (P c).val
  have diff : (offset v P c t).val - (v t).val = -d := sub_sub_cancel_left _ _
  have hd := field_difference (offset v P c t) (v t)
  have price := (hd.1.sum_le_tsum S (fun k _ => negativeRow_nonneg _ k)).trans hd.2
  rw [diff, show plusOne (-d) = plusOne d by simp [plusOne, profile],
    show wiener (-d) = wiener d by simp [wiener]] at price
  have rate := data.nonneg
  have mm := (mass_nonneg _).trans mass
  have scale : 0 ≤ h := (sub_nonneg.mpr hct).trans short
  have horizon := hc.trans (hct.trans ht)
  have lin : plusOne d ≤ F*h :=
    (data.bound c t hc hct ht).trans (mul_le_mul_of_nonneg_left short rate)
  have small : wiener d ≤ F*h :=
    (data.mass c t hc hct ht).trans (mul_le_mul_of_nonneg_left short rate)
  have large : wiener d ≤ F*H :=
    (data.mass c t hc hct ht).trans
      (mul_le_mul_of_nonneg_left ((sub_le_self _ hc).trans ht) rate)
  have mixed := mul_le_mul mass small (mass_nonneg d) mm
  have square := mul_le_mul large small (mass_nonneg d) (mul_nonneg rate horizon)
  rw [← neg_sub]
  simp only [negativeRow, Pi.neg_apply, norm_neg] at price ⊢
  unfold cellRate
  linarith only [price, lin, mixed, square, show 0 ≤ M * (F*h) by positivity,
    show 0 ≤ F*H * (F*h) by positivity]

/-- Rebase the equation at s while keeping c as the anchor of the
primitive. The force cancels row by row, including when c precedes
the start of the arc. -/
theorem Arc.segment_forced (hv : Arc v f L U) (data : Input f P H F)
    (mass : ∀ x ∈ Icc L U, wiener (v x).val ≤ M)
    (hc : 0 ≤ c) (hcs : c ≤ s) (hL : L ≤ s) (hst : s ≤ t) (hU : t ≤ U)
    (ht : t ≤ H) (short : t-c ≤ h) :
    ∃ ρ, ForcedOn (segment v P c s) ρ (fun _ => cellRate H F M * h) (t-s) := by
  let ρ := fun x => vectorField 1 (v (s+x)).val - vectorField 1 (segment v P c s x).val
  have shift : MapsTo (fun x => s+x) (Icc 0 (t-s)) (Icc L U) :=
    fun x hx => ⟨hL.trans (le_add_of_nonneg_right hx.1), by linarith only [hx.2, hU]⟩
  have base : MapsTo (fun x => s+x) (Icc 0 (t-s)) (Icc 0 H) :=
    fun x hx => ⟨add_nonneg (hc.trans hcs) hx.1, by linarith only [hx.2, ht]⟩
  refine ⟨ρ, ?_, continuousOn_const, ?_, ?_, ?_⟩
  · have path : ContinuousOn (fun x => hilbert3 (v (s+x))) (Icc 0 (t-s)) :=
      hv.regular.comp (by fun_prop) shift
    have input : ContinuousOn (fun x => hilbert3 (P (s+x))) (Icc 0 (t-s)) :=
      data.regular.comp (by fun_prop) base
    exact difference_cont path (difference_cont input
      (v := fun _ => P c) continuousOn_const)
  · intro _ _
    have := data.nonneg
    have := (mass_nonneg _).trans (mass s ⟨hL, hst.trans hU⟩)
    have := hc.trans (hcs.trans (hst.trans ht))
    have := (sub_nonneg.mpr (hcs.trans hst)).trans short
    unfold cellRate
    positivity
  · intro x hx k
    have xt : s+x < t := by linarith only [hx.2]
    have dv := hv.equation (s+x)
      ⟨hL.trans (le_add_of_nonneg_right hx.1), xt.trans_le hU⟩ k
    have dp := data.deriv (s+x) ⟨add_nonneg (hc.trans hcs) hx.1, xt.trans_le ht⟩ k
    have dx : HasDerivWithinAt (fun y => s+y) 1 (Ici x) x :=
      ((hasDerivAt_id x).const_add s).hasDerivWithinAt
    have row := (dv.sub (dp.sub_const ((P c).val k))).scomp x dx
      (fun y hy => show s+x ≤ s+y from add_le_add le_rfl hy)
    simpa only [Function.comp_def, one_smul, ρ, Pi.sub_apply, add_sub_cancel_right,
      add_sub_cancel, segment, offset, stateDifference] using row
  · intro x hx S
    have closed : x ∈ Icc 0 (t-s) := ⟨hx.1, hx.2.le⟩
    exact offset_price data (mass _ (shift closed)) hc
      (hcs.trans (le_add_of_nonneg_right hx.1)) (base closed).2
      (by linarith only [hx.2, short]) S

end
end APulso
