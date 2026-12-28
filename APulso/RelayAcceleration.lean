import APulso.RelayRates
import APulso.MarkedRate

/-! Separate the terms in which the transporting row changes from
those in which the transported row changes. -/

namespace APulso.Crosswind.Relay
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section
variable (α b : ℂ)

/-- Change only the transporting factor in the derivative of advection at p. -/
def transporting : ℂ :=
  (projection target (∑ l ∈ support,
    advectTerm (rate α b) (launch α b).val target (target-l))) 2

/-- Change only the transported factor in the same derivative. -/
def transported : ℂ :=
  (projection target (∑ l ∈ support,
    advectTerm (launch α b).val (rate α b) target l)) 2

/-- The contribution from the velocity derivative in row (2,0). -/
def branch : ℂ :=
  (advectTerm (rate α b) (launch α b).val target mode.k) 2

local macro "expand_transfer" : tactic => `(tactic|
  (norm_num [support,Finset.sum_insert,Finset.sum_singleton,projection,advectTerm,
     at_key,seed,nextRow,target,H,V,Launch.raw,Profile.launch,profile,Wave.rows,mode,X,Z,
     Matrix.cons_val_two,freq,PiLp.inner_apply,Fin.sum_univ_three,smul_eq_mul,map_ofNat,Prod.ext_iff]))

theorem branch_eq : branch α b = -4*I*b*star α := by
  unfold branch
  expand_transfer
  erw [born_x α b,born α b]
  ring_nf
  simp

set_option maxHeartbeats 3000000 in
theorem transporting_eq : transporting α b = I*α + branch α b := by
  rw [branch_eq]
  unfold transporting
  expand_transfer
  erw [backwind α b,tall α b,tall_y α b,lower_x α b,born α b,born_x α b]
  ring_nf
  simp [sub_eq_add_neg]

set_option maxHeartbeats 3000000 in
theorem transported_eq : transported α b = 2*I*b*star α := by
  unfold transported
  expand_transfer
  erw [outer α b,receiver α b,partner α b,far α b]
  ring_nf
  simp

theorem acceleration_eq :
    Trip.acceleration (launch α b) target support 2 = 3*I*α - 2*I*b*star α := by
  change (PeriodicStability.laplacian (rate α b) target) 2 + (transporting α b + transported α b) = _
  rw [PeriodicStability.laplacian,PiLp.smul_apply,neighbour,transporting_eq,transported_eq,branch_eq]
  have h : length target ^ 2 = 2 := by
    norm_num [target,length,EuclideanSpace.real_norm_sq_eq,vector,Fin.sum_univ_three,Matrix.cons_val_two]
  rw [h,Complex.real_smul]
  push_cast
  ring

theorem initial_value : marked (launch α b) 0 = 0 := by
  simp [marked,PeriodicIVP.flow.initial,empty]

theorem initial_rate : markedRate (launch α b) 0 = -‖α‖^2 := by
  exact marked_first _ α (by simp [empty]) (at_centre α b) (at_wind α b) (neighbour α b)

theorem initial_second :
    HasDerivWithinAt (markedRate (launch α b)) (5*‖α‖^2 - 4*(b * star α^2).re)
      (Set.Ici 0) 0 := by
  exact marked_second _ support (outside α b) α b (by simp [empty]) (at_centre α b)
    (at_wind α b) (neighbour α b) (receiver α b) (wind α b) (acceleration_eq α b)

/-- Outside this single differentiated input the second rate is
independent of the seed, including the change of the recipient itself. -/
theorem isolate :
    HasDerivWithinAt (markedRate (launch α b))
      (5*‖α‖^2 + (star α * (-I * branch α b)).re) (Set.Ici 0) 0 := by
  apply (initial_second α b).congr_deriv
  rw [branch_eq]
  simp [Complex.mul_re,Complex.mul_im,pow_two]
  ring

end
end APulso.Crosswind.Relay
