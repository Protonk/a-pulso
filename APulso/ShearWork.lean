import APulso.ShearEffect
import APulso.WorkTotals

/-! The gross work sum of a shear can be computed on the occupied
vertical keys and then doubled. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open scoped InnerProductSpace
noncomputable section

theorem orderedWork_neg (u : State) (q p : Lattice) :
    orderedWork u (-q) (-p) = orderedWork u q p := by
  have flip (k : Lattice) (z : CVec) :
      inner ℂ (freq (-k)) (conjVec z) = -star (inner ℂ (freq k) z) := by
    simp [PiLp.inner_apply,freq,conjVec,Fin.sum_univ_three,RCLike.inner_apply,mul_comm]
    abel
  have pair (x y : CVec) :
      inner ℂ (conjVec x) (conjVec y) = star (inner ℂ x y) := by
    simp [PiLp.inner_apply,conjVec,Fin.sum_univ_three,RCLike.inner_apply]
  rw [orderedWork_eq,orderedWork_eq,Sobolev.work,Sobolev.work,
    show -q - -p = -(q-p) by abel,u.property.1.2.1,u.property.1.2.1,u.property.1.2.1,
    flip,pair]
  exact (show ∀ z w : ℂ, (-Complex.I * -star z * star w).re =
    (-Complex.I * z * w).re by intro z w; simp [Complex.mul_re,Complex.mul_im]; ring) _ _

theorem outgoing_neg (u : State) (k : Lattice) :
    outgoingWork u (-k) = outgoingWork u k := by
  unfold outgoingWork
  rw [← (Equiv.neg Lattice).tsum_eq (fun q => max (-orderedWork u (-k) q) 0)]
  simp only [Equiv.neg_apply,orderedWork_neg]

end
end APulso.Brocot

namespace APulso.Interference.Launch
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open APulso.Brocot Finset
open scoped InnerProductSpace
noncomputable section

variable (b : Launch)

theorem work_V (n : ℤ) :
    rowWork b.state (V n) = (star (b.c n) * b.load n).re := by
  rw [rowWork,b.load_eq,b.row,Z_inner]

theorem work_H (m : ℤ) : rowWork b.state (H m) = 0 := by
  rw [rowWork,b.load_off _ (by simp [H,V]) (by simp [H,V])]
  simp

theorem outgoing_H (m : ℤ) : outgoingWork b.state (H m) = 0 := by
  have z := b.advect_off (H m) (by simp [H,V]) (by simp [H,V])
  simp [outgoingWork,orderedWork,incoming,z,projection]

theorem outgoing_V (n : ℤ) : outgoingWork b.state (V n) =
    ∑ j ∈ b.C, max (-(star (b.c n) * b.term n j).re) 0 := by
  have away (p : Lattice) (hp : p ∉ b.C.image V) :
      max (-orderedWork b.state (V n) p) 0 = 0 := by
    simp [orderedWork,b.incoming_outside n p hp]
  rw [outgoingWork,tsum_eq_sum away,sum_image (by intro x _ y _ h; simpa [V] using h)]
  simp only [orderedWork,b.term_at,b.row,Z_inner]

end
end APulso.Interference.Launch
