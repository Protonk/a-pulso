import APulso.ThreeEdges
import APulso.RedistributionRise

/-! An arbitrarily fast opening rise on global coasts. Every signed key
with nonzero redistribution is shrinking and receives zero net work. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime
noncomputable section

theorem shrinks_of_zero_work {u : State} {k : Lattice}
    (active : redistribution u k ≠ 0) (zero : rowWork u k = 0) : gain u k < 0 := by
  have pos : 0 < ‖u.val k‖ := by
    by_contra! h
    have b := redistribution_bound u k
    rw [le_antisymm h (norm_nonneg _),zero_mul] at b
    exact active (abs_nonpos_iff.mp b)
  have nz : k ≠ 0 := by
    rintro rfl
    simp [u.property.1.1] at pos
  have len := zero_lt_one.trans_le (frequency_gap nz)
  rw [gain,zero]
  exact sub_neg.mpr (by positivity)

end
end APulso.Brocot

namespace APulso.Interference.Separate
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset
open Complex (I)
noncomputable section

variable (r : ℝ)

def wind (m : ℤ) : ℂ :=
  if m = 2 ∨ m = -2 ∨ m = 4 ∨ m = -4 then r else
  if m = 6 then I*r/2 else if m = -6 then -I*r/2 else 0

def cargo (j : ℤ) : ℂ :=
  if j = 1 then I*r else if j = 5 then r else if j = 7 then -I*r else 0

def launch : Launch where
  A := {-6,-4,-2,2,4,6}
  C := {1,5,7}
  a := wind r
  c := cargo r
  a0 := by norm_num [wind]
  real m := by
    simp only [wind,neg_eq_iff_eq_neg,neg_neg]
    split_ifs <;> try omega
    all_goals simp
  shear m hm := by
    simp only [mem_insert,mem_singleton,not_or] at hm
    unfold wind
    split_ifs <;> first | rfl | omega
  vertical j hj := by
    simp only [mem_insert,mem_singleton,not_or] at hj
    simp [cargo,hj.1,hj.2.1,hj.2.2]

abbrev u := (launch r).state

theorem global : 0 < observable (u r) := (launch r).global

theorem edges : (launch r).edge 5 1 = r^3 ∧ (launch r).edge 7 5 = r^3 ∧
    (launch r).edge 7 1 = -r^3/2 := by
  norm_num [Launch.edge,Launch.term,launch,wind,cargo,Complex.mul_re,Complex.mul_im]
  repeat' first | apply And.intro | ring

theorem readings :
    rowWork (u r) (V 1) = -r^3/2 ∧ rowWork (u r) (V 5) = 0 ∧ rowWork (u r) (V 7) = r^3/2 ∧
    redistribution (u r) (V 1) = 0 ∧ redistribution (u r) (V 5) = 96*r^3 ∧
    redistribution (u r) (V 7) = 0 := by
  obtain ⟨a,b,c⟩ := edges r
  have h := (launch r).three_readings (a := 1) (m := 5) (z := 7) rfl
    (by decide) (by decide) (by decide)
  dsimp only at h
  rw [a,b,c] at h
  obtain ⟨l,m,n,x,y,z⟩ := h
  rw [u,l,m,n,x,y,z]
  norm_num
  all_goals (repeat' constructor) <;> ring

theorem apart (k : Lattice) : rowWork (u r) k = 0 ∨ redistribution (u r) k = 0 := by
  by_cases off : k ∉ (launch r).A.image H ∪ (launch r).C.image V ∪
      (launch r).C.image (fun j => -V j)
  · have h : (u r).val k = 0 := (launch r).support k off
    left
    simp [rowWork,h]
  have row (j : ℤ) (hj : j ∈ (launch r).C) :
      rowWork (u r) (V j) = 0 ∨ redistribution (u r) (V j) = 0 := by
    simp only [launch,mem_insert,mem_singleton] at hj
    obtain ⟨_,m,_,x,_,z⟩ := readings r
    rcases hj with rfl|rfl|rfl
    · exact .inr x
    · exact .inl m
    exact .inr z
  push Not at off
  simp only [mem_union,mem_image] at off
  rcases off with ((⟨m,_,rfl⟩|⟨j,h,rfl⟩)|⟨j,h,rfl⟩)
  · exact .inl ((launch r).work_H m)
  · exact row j h
  rw [rowWork_neg,redistribution_neg]
  exact row j h

theorem totals : slopeSize (u r) = 214*r^2 ∧ loss (u r) = 7552*r^2 ∧
    production (u r) = 48*r^3 := by
  obtain ⟨a,b,c,_⟩ := readings r
  unfold u at *
  rw [Launch.slopeSize_eq,Launch.dissipation_eq,Launch.production_eq,
    show (launch r).C = {1,5,7} from rfl]
  simp only [sum_insert (show (1:ℤ) ∉ ({5,7} : Finset ℤ) by decide),
    sum_pair (show (5:ℤ) ≠ 7 by decide),a,b,c]
  norm_num [launch,wind,cargo,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  exact ⟨by ring,by ring,by ring⟩

/-- No bound on the opening rate relative to the squared slope can
force simultaneous nonzero work and redistribution at even one key. -/
theorem fast {M : ℝ} (hM : 0 ≤ M) :
    ∃ v : State, 0 < observable v ∧ M * (1 + slopeSize v) < production v - loss v ∧
      ∀ k, redistribution v k ≠ 0 → rowWork v k = 0 ∧ gain v k < 0 := by
  let t := 158 + 5*M
  refine ⟨u t,global t,?_,fun k hk => ?_⟩
  · obtain ⟨a,b,c⟩ := totals t
    rw [a,b,c]
    have h : 1 ≤ t ^ 2 := one_le_pow₀ (by unfold t; linarith)
    have ht : t = 158 + 5*M := rfl
    nlinarith only [h,hM,mul_le_mul_of_nonneg_left h hM,
      congrArg (fun x => x * t^2) ht]
  · have z := (apart t k).resolve_right hk
    exact ⟨z,shrinks_of_zero_work hk z⟩

end
end APulso.Interference.Separate
