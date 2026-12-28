import APulso.Redistribution
import APulso.ShearWork

/-! Read the signed sum directly on a shear launch. Only the launch has
finite support. No projection of the subsequent coast is required. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Finset
noncomputable section

theorem redistribution_neg (u : State) (k : Lattice) :
    redistribution u (-k) = redistribution u k := by
  unfold redistribution
  apply tsum_congr
  intro q
  have h : pairPart (-k) u.val = pairPart k u.val := by
    funext p
    simp [pairPart,Rows.pair,or_comm]
  simp [weightedEffect,MildState.length_neg,effect,h,Rows.pair,or_comm]

theorem weightedEffect_neg (u : State) (k q : Lattice) :
    weightedEffect u k (-q) = weightedEffect u k q := by
  simp only [weightedEffect,MildState.length_neg,effect_presence,outsideReceipt,
    Rows.paired,rowWork_neg]

end
end APulso.Brocot

namespace APulso.Interference.Launch
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset
noncomputable section

variable (b : Launch)

theorem sum_rows (f : Lattice → ℝ) (off : ∀ k, b.state.val k = 0 → f k = 0)
    (flip : ∀ j, f (-V j) = f (V j)) :
    ∑' k, f k = (∑ m ∈ b.A, f (H m)) + 2 * ∑ j ∈ b.C, f (V j) := by
  have hv : Disjoint (b.A.image H) (b.C.image V) := by
    simp [Finset.disjoint_left,H,V]
  have both : Disjoint (b.A.image H ∪ b.C.image V) (b.C.image (fun j => -V j)) := by
    rw [Finset.disjoint_union_left]
    constructor <;> simp [Finset.disjoint_left,H,V]
  rw [tsum_eq_sum (fun k h => off k (b.support k h)),sum_union both,sum_union hv,
    sum_image (by intro i _ j _; simp [H]),sum_image (by intro i _ j _; simp [V]),
    sum_image (by intro i _ j _; simp [V])]
  simp only [flip]
  ring

theorem production_eq :
    production b.state = 2 * ∑ j ∈ b.C, (1 + (j:ℝ)^2) * rowWork b.state (V j) := by
  change (∑' k, length k ^ 2 * rowWork b.state k) = _
  rw [b.sum_rows _ (by intro k hk; simp [rowWork,hk])
    (by intro j; rw [MildState.length_neg,rowWork_neg])]
  simp [b.work_H,V_sq]

theorem dissipation_eq :
    loss b.state = (∑ m ∈ b.A, (m:ℝ)^2 * (m:ℝ)^2 * ‖b.a m‖ ^ 2) +
      2 * ∑ j ∈ b.C, (1 + (j:ℝ)^2) * (1 + (j:ℝ)^2) * ‖b.c j‖ ^ 2 := by
  unfold loss Brocot.dissipation
  rw [b.sum_rows _ (by intro k hk; simp [hk])
    (by intro j; simp only [MildState.length_neg,mirror_norm b.state.property.1])]
  simp only [H_sq,V_sq,b.horizontal,b.row,X_norm,Z_norm]

theorem slopeSize_eq :
    slopeSize b.state = (∑ m ∈ b.A, (m:ℝ)^2 * ‖b.a m‖ ^ 2) +
      2 * ∑ j ∈ b.C, (1 + (j:ℝ)^2) * ‖b.c j‖ ^ 2 := by
  rw [← Brocot.slopeSize_eq]
  unfold meter
  rw [b.sum_rows _ (by intro k hk; simp [hk])
    (by intro j; simp only [MildState.length_neg,mirror_norm b.state.property.1])]
  simp only [H_sq,V_sq,b.horizontal,b.row,X_norm,Z_norm]

theorem redistribution_V (n : ℤ) :
    redistribution b.state (V n) =
      2 * ∑ j ∈ b.C, ((n:ℝ)^2 - (j:ℝ)^2) * (star (b.term n j) * b.c n).re := by
  have wind (m : ℤ) : weightedEffect b.state (V n) (H m) = 0 := by
    simp [weightedEffect,effect_presence,outsideReceipt,← b.masked,work_H]
  unfold redistribution
  rw [b.sum_rows _ (by intro k h; simp [weightedEffect,effect,h])
    (fun j => weightedEffect_neg _ _ _)]
  simp only [wind,sum_const_zero,zero_add]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : n = j
  · simp [weightedEffect,h]
  rw [weightedEffect,effect_presence,b.removal_eq h,V_sq,V_sq]
  ring

end
end APulso.Interference.Launch
