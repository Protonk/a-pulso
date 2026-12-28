import APulso.RelayBalance

/-! Only the launch sum is finite. In the rate at p the negative
horizontal wave at (−2,0) transports the vertical input at (3,−1). -/

namespace APulso.Crosswind.Balance
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section
variable (b c m : ℝ) (α : ℂ)

theorem at_key (k : Lattice) :
    (launch b c m α).val k = (state α 1).val k + Wave.rows Relay.seed (b*I) k +
      α.im • (Wave.rows (side 1) (c*I) k + Wave.rows (side 3) m k) := rfl

private def support : Finset Lattice :=
  {Relay.seed.k,-Relay.seed.k,(side 3).k,-(side 3).k} ∪ keys

private theorem off_support (k : Lattice) (hk : k ∉ support) :
    (launch b c m α).val k = 0 := by
  simp only [support,Finset.mem_union,not_or] at hk
  have h : k ∉ ({(side 1).k,-(side 1).k} : Finset Lattice) := by
    intro h
    apply hk.2
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> decide
  have a := hk.1
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at a
  rw [at_key,off _ _ _ hk.2,Wave.rows_off _ _ (by simp [a]),
    Wave.rows_off _ _ h,Wave.rows_off _ _ (by simp [a])]
  simp

abbrev rate := vectorField 1 (launch b c m α).val

private theorem finite (k : Lattice) :
    rate b c m α k = laplacian (launch b c m α).val k +
      projection k (∑ l ∈ support, advectTerm (launch b c m α).val (launch b c m α).val k l) := by
  rw [rate,vectorField,one_smul,bilinear,tsum_eq_sum (s := support)
    (fun p hp => by simp [advectTerm,off_support b c m α p hp])]

local macro "read_launch" : tactic => `(tactic|
  (norm_num [at_key,atRow,Relay.seed,nextRow,target,H,V,Launch.raw,Profile.launch,
    profile,Wave.rows,mode,side,X,Z,Matrix.cons_val_two,Complex.real_smul,smul_eq_mul,map_ofNat]))

theorem initial :
    (launch b c m α).val (V 0) 2 = α ∧ (launch b c m α).val target 2 = c*I*α.im ∧
    (launch b c m α).val (H 1) 0 = 1 ∧ (launch b c m α).val mode.k 1 = 1 := by
  read_launch
  ring

private theorem sq (p : Lattice) :
    length p ^ 2 = (p.1 : ℝ)^2 + (p.2.1 : ℝ)^2 + (p.2.2 : ℝ)^2 := by
  norm_num [length,EuclideanSpace.real_norm_sq_eq,vector,Fin.sum_univ_three,Matrix.cons_val_two]

local macro "read_rate" : tactic => `(tactic|
  (rw [finite,projection,← Complex.ofReal_pow,sq]
   norm_num [support,keys,Finset.insert_union,Finset.singleton_union,Finset.sum_insert,
     Finset.sum_singleton,PeriodicStability.laplacian,sq,advectTerm,at_key,atRow,Relay.seed,
     nextRow,target,H,V,Launch.raw,Profile.launch,profile,Wave.rows,mode,side,X,Z,Matrix.cons_val_two,
     freq,PiLp.inner_apply,Fin.sum_univ_three,Complex.real_smul,smul_eq_mul,map_ofNat,Prod.ext_iff]
   all_goals ring_nf
   all_goals simp [Complex.I_sq] <;> ring))

set_option maxHeartbeats 3500000

theorem wave : rate b c m α mode.k 1 = 4*(b-1) := by
  read_rate

theorem wind : rate b c m α (H 1) 0 = -1-b := by
  read_rate

theorem recipient : rate b c m α (V 0) 2 = b*I*star α + c*α.im := by
  read_rate

theorem neighbour :
    rate b c m α target 2 = -2*c*I*α.im - I*α + star α + I*m*α.im := by
  read_rate

/-- Removing just this summand from the rate at p removes all m dependence. -/
theorem carried :
    advectTerm (launch b c m α).val (launch b c m α).val target (-mode.k) 2 = I*m*α.im := by
  norm_num [advectTerm,at_key,atRow,Relay.seed,nextRow,target,Launch.raw,Profile.launch,
    profile,Wave.rows,mode,side,X,Z,Matrix.cons_val_two,freq,PiLp.inner_apply,
    Fin.sum_univ_three,Complex.real_smul,smul_eq_mul]
  ring

end
end APulso.Crosswind.Balance
