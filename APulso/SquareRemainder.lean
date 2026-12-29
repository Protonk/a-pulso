import APulso.SquareRate
import APulso.Pulse

/-! The effect of completing some rows on the rates of positive squares.
All four contributions stay fixed. Each replacement in the product rule
uses the same increment of the nonlinear field. -/

namespace APulso.SquareRemainder
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot FourierProducts RelayPositive SupplyBound SquareRate Set
open scoped InnerProductSpace
noncomputable section

/-- An addition leaves all the rows of a given split untouched. -/
def Off (w : State) (k p : Lattice) : Prop :=
  w.val k = 0 ∧ w.val p = 0 ∧ w.val (k-p) = 0

def Away (w : State) (p p' k k' : Lattice) : Prop :=
  Off w k p ∧ Off w k' p' ∧ Off w k' p ∧ Off w k p'

/-- Both mixed terms are needed when the dividing radius moves. -/
def supply (h w : State) : Coeffs :=
  bilinear h.val w.val + bilinear w.val h.val + bilinear w.val w.val

private theorem conv (u v : State) : converges u.val v.val :=
  convolution_converges
    (lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2)
    (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2)

theorem drive_add (h w : State) (g : Coeffs) :
    drive (addKick h w) g = drive h g + supply h w := by
  funext k
  have eq := subtract_vector_fields h.val w.val (conv h h) (conv h w) (conv w h) (conv w w) k
  simp only [drive, supply, addKick, Pi.add_apply]
  rw [← eq]
  abel

/-- Replace the output, the transported row and the transporting row in turn. -/
def variation (h : State) (d : Coeffs) (k q : Lattice) : ℝ :=
  along (d k) (incoming h k q) + along (h.val k)
    (interaction k q (h.val (k-q)) (d q) + interaction k q (d (k-q)) (h.val q))

def change (h : State) (d : Coeffs) (k p : Lattice) : ℝ :=
  length k * (variation h d k p + variation h d k (k-p))

/-- On a positive square this applies the differential of the log ratio to d. -/
def read (h : State) (d : Coeffs) (p p' k k' : Lattice) : ℝ :=
  change h d k p / c h (k,p) + change h d k' p' / c h (k',p') -
    change h d k' p / c h (k',p) - change h d k p' / c h (k,p')

def response (h w : State) (p p' k k' : Lattice) : ℝ :=
  read h (supply h w) p p' k k'

variable {p p' k k' : Lattice} {a w : State}

theorem Off.reverse (hw : Off w k p) : Off w k (k-p) :=
  ⟨hw.1, hw.2.2, by rw [sub_sub_cancel]; exact hw.2.1⟩

theorem Off.add (ha : Off a k p) (hw : Off w k p) : Off (addKick a w) k p := by
  simp only [Off, addKick, Pi.add_apply, ha.1, ha.2.1, ha.2.2, hw.1, hw.2.1, hw.2.2, add_zero,
    and_self]

theorem Away.add (ha : Away a p p' k k') (hw : Away w p p' k k') :
    Away (addKick a w) p p' k k' :=
  ⟨ha.1.add hw.1, ha.2.1.add hw.2.1, ha.2.2.1.add hw.2.2.1, ha.2.2.2.add hw.2.2.2⟩

theorem contribution_add (h : State) (hw : Off w k p) :
    c (addKick h w) (k,p) = c h (k,p) := by
  simp only [c, incoming_eq, sub_sub_cancel, addKick, Pi.add_apply, hw.1, hw.2.1, hw.2.2, add_zero]

private theorem order_add (h : State) (g : Coeffs) (hw : Off w k p) :
    orderedDrive (addKick h w) g k p =
      orderedDrive h g k p + variation h (supply h w) k p := by
  simp only [orderedDrive, correction, incoming_eq, variation, drive_add,
    show (addKick h w).val = h.val + w.val from rfl, Pi.add_apply, hw.1, hw.2.1, hw.2.2,
    add_zero, map_add, add_apply, along, inner_add_left, inner_add_right, Complex.add_re]
  ring

theorem adjustment_add (h : State) (g : Coeffs) (hw : Off w k p) :
    adjustment (addKick h w) g k p = adjustment h g k p + change h (supply h w) k p := by
  rw [adjustment, order_add h g hw, order_add h g hw.reverse, adjustment, change]
  ring

theorem balance_add (h : State) (g : Coeffs) (hw : Away w p p' k k') :
    balance (addKick h w) g p p' k k' = balance h g p p' k k' + response h w p p' k k' := by
  simp only [balance, response, read, adjustment_add h g hw.1, adjustment_add h g hw.2.1,
    adjustment_add h g hw.2.2.1, adjustment_add h g hw.2.2.2, contribution_add h hw.1,
    contribution_add h hw.2.1, contribution_add h hw.2.2.1, contribution_add h hw.2.2.2, add_div]
  ring

/-- Enlarge the known part by a, then supply w to that enlarged part. -/
theorem response_append (h : State) (ha : Away a p p' k k') (hw : Away w p p' k k') :
    response h (addKick a w) p p' k k' =
      response h a p p' k k' + response (addKick h a) w p p' k k' := by
  have eq := balance_add h 0 (ha.add hw)
  rw [show addKick h (addKick a w) = addKick (addKick h a) w from
    Subtype.ext (add_assoc h.val a.val w.val).symm, balance_add _ _ hw, balance_add _ _ ha] at eq
  linarith

/-- Evaluate the operation at an actual date of a forced motion. -/
theorem log_rate {u : ℝ → State} {f : ℝ → Coeffs} {s b t : ℝ}
    (arc : Arc u f s b) (ht : t ∈ Ico s b) {h : State} (eq : u t = addKick h w)
    (hw : Away w p p' k k') (h11 : 0 < c h (k,p)) (h22 : 0 < c h (k',p'))
    (h12 : 0 < c h (k',p)) (h21 : 0 < c h (k,p')) :
    HasDerivWithinAt (fun r => Real.log (ratio (u r) p p' k k'))
      (-(mark p p' k k' : ℝ) + balance h (f t) p p' k k' + response h w p p' k k')
      (Ici t) t := by
  have pos {i j : Lattice} (off : Off w i j) (hp : 0 < c h (i,j)) : 0 < c (u t) (i,j) := by
    rwa [eq, contribution_add h off]
  have d := log_ratio_rate arc ht (pos hw.1 h11) (pos hw.2.1 h22)
    (pos hw.2.2.1 h12) (pos hw.2.2.2 h21)
  rwa [eq, balance_add _ _ hw, ← add_assoc] at d

end
end APulso.SquareRemainder
