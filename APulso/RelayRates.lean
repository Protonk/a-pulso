import APulso.RelayLaunch

namespace APulso.Crosswind.Relay
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section
variable (α b : ℂ)

abbrev rate := vectorField 1 (launch α b).val

private theorem finite (k : Lattice) :
    rate α b k = laplacian (launch α b).val k +
      projection k (∑ l ∈ support, advectTerm (launch α b).val (launch α b).val k l) := by
  rw [rate,vectorField,one_smul,bilinear,
    tsum_eq_sum (s := support) (fun p hp => by simp [advectTerm,outside α b p hp])]

private theorem sq (p : Lattice) :
    length p ^ 2 = (p.1 : ℝ)^2 + (p.2.1 : ℝ)^2 + (p.2.2 : ℝ)^2 := by
  norm_num [length,EuclideanSpace.real_norm_sq_eq,vector,Fin.sum_univ_three,Matrix.cons_val_two]

local macro "expand_rate" : tactic => `(tactic|
  (rw [finite,projection,← Complex.ofReal_pow,sq]
   norm_num [support,Finset.sum_insert,Finset.sum_singleton,PeriodicStability.laplacian,sq,
     advectTerm,at_key,seed,nextRow,target,H,V,Launch.raw,Profile.launch,profile,Wave.rows,
     mode,X,Z,Matrix.cons_val_two,freq,PiLp.inner_apply,Fin.sum_univ_three,smul_eq_mul,map_ofNat,Prod.ext_iff]
   all_goals ring_nf
   all_goals simp [Complex.I_sq] <;> ring))

set_option maxHeartbeats 3000000

theorem receiver : rate α b (V 0) 2 = b * star α := by
  expand_rate

theorem neighbour : rate α b target 2 = -I * α := by
  expand_rate

theorem wind : rate α b (H 1) 0 = -1 := by
  expand_rate

theorem backwind : rate α b (H (-1)) 0 = -1 := by
  expand_rate

theorem born : rate α b mode.k 1 = -4 * I * b := by
  expand_rate

theorem outer : rate α b (V (-2)) 2 = 0 := by
  expand_rate

theorem partner : rate α b (-V 2) 2 = star α := by
  expand_rate

theorem far : rate α b (3,0,0) 2 = 0 := by
  expand_rate

theorem lower_x : rate α b (2,-1,0) 0 = 0 := by
  expand_rate

theorem tall : rate α b (H (-2)) 0 = 0 := by
  expand_rate

theorem tall_y : rate α b (H (-2)) 1 = 0 := by
  expand_rate

theorem born_x : rate α b mode.k 0 = 0 := by
  expand_rate

end
end APulso.Crosswind.Relay
