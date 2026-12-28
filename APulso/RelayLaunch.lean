import APulso.CrosswindLaunch
import APulso.LaunchAcceleration

/-! The horizontal wave at (2,0) starts absent. The modes at
(0,-1) and (2,1) can supply it while the whole fluid coasts. -/

namespace APulso.Crosswind.Relay
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section

def seed : Wave.Mode where
  k := nextRow
  nz := by decide
  v := WithLp.toLp 2 ![-1,2,0]
  real := by ext i; fin_cases i <;> simp [conjVec,Matrix.cons_val_two,map_ofNat]
  div := by norm_num [map_ofNat,PiLp.inner_apply,nextRow,freq,Fin.sum_univ_three,Matrix.cons_val_two]

def launch (α b : ℂ) := addKick (profile α).state (Wave.harmonic seed b)

variable (α b : ℂ)

theorem at_key (k : Lattice) :
    (launch α b).val k = (profile α).launch.raw k + Wave.rows seed b k := rfl

def support : Finset Lattice :=
  {H 1,H (-1),V 0,V 1,-V 0,-V 1,seed.k,-seed.k}

theorem outside (k : Lattice) (hk : k ∉ support) : (launch α b).val k = 0 := by
  simp only [support,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  rw [at_key,Wave.rows_off _ _ (by simp [hk]),add_zero]
  by_cases h : k ∈ (profile α).launch.A.image H ∪ (profile α).launch.C.image V ∪
      (profile α).launch.C.image (fun j => -V j)
  · simp only [Profile.launch,profile,Finset.mem_union,Finset.mem_image,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Icc] at h
    rcases h with ((⟨j,h,rfl⟩|⟨j,⟨l,r⟩,rfl⟩)|⟨j,⟨l,r⟩,rfl⟩)
    · rcases h with rfl|rfl <;> simp at hk
    all_goals have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    all_goals rcases hj with rfl|rfl|rfl
    all_goals first | solve | simp at hk | norm_num [Launch.raw,Profile.launch,profile,V]
  exact Launch.support _ _ h

theorem empty : (launch α b).val target = 0 := outside _ _ _ (by decide)

theorem vacant : (launch α b).val mode.k = 0 := outside _ _ _ (by decide)

theorem at_centre : (launch α b).val (V 0) 2 = α := by
  norm_num [at_key,seed,nextRow,V,Launch.raw,Profile.launch,profile,Wave.rows,Z,Matrix.cons_val_two]

theorem at_wind : (launch α b).val (H 1) 0 = 1 := by
  norm_num [at_key,seed,nextRow,H,Launch.raw,Profile.launch,profile,Wave.rows,X]

end
end APulso.Crosswind.Relay
