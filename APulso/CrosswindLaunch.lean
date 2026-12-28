import APulso.CentreProfile
import APulso.Wave

/-! The branch (−1,−1) → (1,−1) opens at launch under a horizontal
wave at (2,0). Only the initial sum has finite support. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section

def profile (α : ℂ) : Profile where
  c j := if j = 0 then α else if j = 1 then I * α else 0
  width := 1
  off j h := by split_ifs <;> first | rfl | omega

def mode : Wave.Mode where
  k := (2,0,0)
  nz := by decide
  v := WithLp.toLp 2 ![0,1,0]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [PiLp.inner_apply,freq,Fin.sum_univ_three,Matrix.cons_val_two]

def state (α a : ℂ) := addKick (profile α).state (Wave.harmonic mode a)
def target : Lattice := (1,-1,0)

variable (α a : ℂ)

theorem state_zero : state α 0 = (profile α).state := by
  apply Subtype.ext
  change _ + Wave.rows mode 0 = _
  have h : Wave.rows mode 0 = 0 := by funext k; unfold Wave.rows; split_ifs <;> simp
  rw [h,add_zero]

theorem atRow (p : Lattice) :
    (state α a).val p = (profile α).launch.raw p + Wave.rows mode a p := rfl

theorem empty : (state α a).val target 2 = 0 := by
  norm_num [atRow,target,Launch.raw,Profile.launch,profile,Wave.rows,mode,Z,Matrix.cons_val_two]

theorem centre : (state α a).val (V 0) 2 = α := by
  norm_num [atRow,V,Launch.raw,Profile.launch,profile,Wave.rows,mode,Z,Matrix.cons_val_two]

theorem wind : (state α a).val (H 1) 0 = 1 := by
  norm_num [atRow,H,Launch.raw,Profile.launch,profile,Wave.rows,mode,X]

def keys : Finset Lattice :=
  {H 1,H (-1),V 0,V 1,V (-1),-V 0,-V 1,-V (-1),mode.k,-mode.k}

theorem off (p : Lattice) (hp : p ∉ keys) : (state α a).val p = 0 := by
  simp only [keys,Finset.mem_insert,Finset.mem_singleton,not_or] at hp
  rw [atRow,Wave.rows_off _ _ (by simp [hp]),add_zero]
  apply Launch.support
  simp only [Profile.launch,profile,Finset.mem_union,Finset.mem_image,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Icc]
  rintro ((⟨j,h,rfl⟩|⟨j,⟨l,r⟩,rfl⟩)|⟨j,⟨l,r⟩,rfl⟩)
  · rcases h with rfl|rfl <;> simp at hp
  all_goals have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  all_goals rcases hj with rfl|rfl|rfl <;> simp at hp

set_option maxHeartbeats 3000000 in
theorem field : vectorField 1 (state α a).val target 2 = -I*α + a*star α := by
  rw [vectorField,bilinear,tsum_eq_sum (s := keys) (fun p hp => by simp [advectTerm,off α a p hp])]
  rw [projection]
  norm_num [keys,Finset.sum_insert,Finset.sum_singleton,PeriodicStability.laplacian,
    advectTerm,atRow,target,H,V,Launch.raw,Profile.launch,profile,Wave.rows,mode,X,Z,
    Matrix.cons_val_two,freq,PiLp.inner_apply,Fin.sum_univ_three,smul_eq_mul]
  linear_combination -(a * (starRingEnd ℂ) α) * Complex.I_sq

/-- A horizontal row absent at launch. The two horizontal waves
generate it even in the case of permanent agreement. -/
def nextRow : Lattice := (2,1,0)

set_option maxHeartbeats 3000000 in
theorem generated_field : vectorField 1 (state α a).val nextRow 1 = -6*I*a/5 := by
  rw [vectorField,bilinear,tsum_eq_sum (s := keys) (fun p hp => by simp [advectTerm,off α a p hp])]
  have len : length nextRow ^ 2 = 5 := by
    norm_num [nextRow,length,EuclideanSpace.real_norm_sq_eq,vector,Fin.sum_univ_three,Matrix.cons_val_two]
  rw [projection,← Complex.ofReal_pow,len]
  norm_num [keys,Finset.sum_insert,Finset.sum_singleton,PeriodicStability.laplacian,
    advectTerm,atRow,nextRow,H,V,Launch.raw,Profile.launch,profile,Wave.rows,mode,X,Z,
    Matrix.cons_val_two,freq,PiLp.inner_apply,Fin.sum_univ_three,smul_eq_mul,map_ofNat]
  split_ifs with hz
  · simp [smul_eq_mul]
    ring
  exact (hz rfl).elim

end
end APulso.Crosswind
