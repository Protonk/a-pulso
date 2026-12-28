import APulso.ShearRedistribution

/-! When can the two signed readings live on disjoint rows?
With three vertical rows, the middle squared frequency is forced. -/

namespace APulso.Interference.Launch
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open APulso.Brocot Finset
noncomputable section

variable (b : Launch)

/-- Work at the vertical row n supplied along the edge from j. -/
def edge (n j : ℤ) := (star (b.c n) * b.term n j).re

theorem edge_reverse (n j : ℤ) : b.edge n j = -b.edge j n := by
  unfold edge term
  rw [← neg_sub j n,b.real]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem edge_self (n : ℤ) : b.edge n n = 0 := by
  simp [edge,term,b.a0]

theorem edge_sum (n : ℤ) : rowWork b.state (V n) = ∑ j ∈ b.C, b.edge n j := by
  rw [b.work_V,load,Finset.mul_sum,Complex.re_sum]
  rfl

theorem edge_moment (n : ℤ) : redistribution b.state (V n) =
    2 * ∑ j ∈ b.C, ((n:ℝ)^2 - (j:ℝ)^2) * b.edge n j := by
  rw [b.redistribution_V]
  congr 1
  apply sum_congr rfl
  intro j _
  apply congrArg (fun x => ((n:ℝ)^2 - (j:ℝ)^2) * x)
  simp [edge,Complex.mul_re]
  ring

variable {a m z : ℤ}

private theorem three {f : ℤ → ℝ} (rows : b.C = {a,m,z}) (am : a ≠ m)
    (az : a ≠ z) (mz : m ≠ z) : ∑ j ∈ b.C, f j = f a + (f m + f z) := by
  rw [rows,sum_insert (by simp [am,az]),sum_pair mz]

theorem three_readings (rows : b.C = {a,m,z}) (am : a ≠ m) (az : a ≠ z) (mz : m ≠ z) :
    let x := b.edge m a
    let y := b.edge z m
    let c := b.edge z a
    let d := (m:ℝ)^2 - (a:ℝ)^2
    let e := (z:ℝ)^2 - (m:ℝ)^2
    rowWork b.state (V a) = -x-c ∧
    rowWork b.state (V m) = x-y ∧
    rowWork b.state (V z) = y+c ∧
    redistribution b.state (V a) = 2 * (d*x + (d+e)*c) ∧
    redistribution b.state (V m) = 2 * (d*x + e*y) ∧
    redistribution b.state (V z) = 2 * (e*y + (d+e)*c) := by
  simp only [b.edge_sum,b.edge_moment,b.three rows am az mz,b.edge_self,
    b.edge_reverse a m,b.edge_reverse a z,b.edge_reverse m z]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

private theorem midpoint (rows : b.C = {a,m,z}) (am : a ≠ m) (az : a ≠ z) (mz : m ≠ z)
    (pos : 0 < production b.state)
    (apart : ∀ j, rowWork b.state (V j) = 0 ∨ redistribution b.state (V j) = 0)
    (active : redistribution b.state (V m) ≠ 0) :
    2 * (m:ℝ)^2 = (a:ℝ)^2 + (z:ℝ)^2 := by
  obtain ⟨l,h,r,p,q,t⟩ := b.three_readings rows am az mz
  have zero := (apart m).resolve_right active
  have xy : b.edge m a = b.edge z m := sub_eq_zero.mp (h.symm.trans zero)
  have balance : rowWork b.state (V a) + rowWork b.state (V z) = 0 := by
    linarith only [l,h,r,zero]
  rw [b.production_eq,b.three rows am az mz,zero] at pos
  have left : redistribution b.state (V a) = 0 := by
    rcases apart a with w|w
    · rw [w,show rowWork b.state (V z) = 0 by linarith only [w,balance]] at pos
      simp at pos
    exact w
  have right : redistribution b.state (V z) = 0 := by
    rcases apart z with w|w
    · rw [w,show rowWork b.state (V a) = 0 by linarith only [w,balance]] at pos
      simp at pos
    exact w
  rw [← xy] at q t
  have ne : b.edge m a ≠ 0 := by
    intro h0
    apply active
    rw [q,h0]
    ring
  apply mul_right_cancel₀ ne
  linarith only [p,t,left,right]

/-- The statement is independent of how the work was produced by the
horizontal coefficients. The three squared frequencies are ordered. -/
theorem spacing (rows : b.C = {a,m,z}) (am : (a:ℝ)^2 < (m:ℝ)^2)
    (mz : (m:ℝ)^2 < (z:ℝ)^2) (pos : 0 < production b.state)
    (apart : ∀ j, rowWork b.state (V j) = 0 ∨ redistribution b.state (V j) = 0) :
    2 * (m:ℝ)^2 = (a:ℝ)^2 + (z:ℝ)^2 := by
  have d : a ≠ m := by rintro rfl; exact lt_irrefl _ am
  have e : m ≠ z := by rintro rfl; exact lt_irrefl _ mz
  have f : a ≠ z := by rintro rfl; exact lt_asymm am mz
  have l : redistribution b.state (V a) = 0 := by
    by_contra ne
    have q := b.midpoint (show b.C = {m,a,z} by rw [rows,insert_comm])
      d.symm e f pos apart ne
    linarith
  have r : redistribution b.state (V z) = 0 := by
    by_contra ne
    have q := b.midpoint (show b.C = {a,z,m} by rw [rows,pair_comm m])
      f d e.symm pos apart ne
    linarith
  apply b.midpoint rows d f e pos apart
  intro h
  obtain ⟨x,y,w,p,q,t⟩ := b.three_readings rows d f e
  rw [b.production_eq,b.three rows d f e,x,y,w] at pos
  linarith only [pos,p,q,t,l,h,r]

end
end APulso.Interference.Launch
