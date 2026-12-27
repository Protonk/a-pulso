import APulso.Incoming
import APulso.PlanarCoast

/-! A finite shear and one longitudinal frequency of vertical velocity.
Only the launch has finite support. Its unforced future is global. -/

namespace APulso.Interference
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset
open scoped InnerProductSpace
noncomputable section

def H (m : ℤ) : Lattice := (0,m,0)
def V (n : ℤ) : Lattice := (1,n,0)

def X (a : ℂ) : CVec := WithLp.toLp 2 ![a,0,0]
def Z (c : ℂ) : CVec := WithLp.toLp 2 ![0,0,c]

@[simp] theorem X_zero : X 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem Z_zero : Z 0 = 0 := by ext i; fin_cases i <;> rfl
theorem X_norm (z : ℂ) : ‖X z‖ ^ 2 = ‖z‖ ^ 2 := by
  simp [X,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]
theorem Z_norm (z : ℂ) : ‖Z z‖ ^ 2 = ‖z‖ ^ 2 := by
  simp [Z,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]
theorem Z_inner (x y : ℂ) : inner ℂ (Z x) (Z y) = star x * y := by
  simp [Z,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two,RCLike.inner_apply,mul_comm]

structure Launch where
  A : Finset ℤ
  C : Finset ℤ
  a : ℤ → ℂ
  c : ℤ → ℂ
  a0 : a 0 = 0
  real : ∀ m, a (-m) = star (a m)
  shear : ∀ m ∉ A, a m = 0
  vertical : ∀ n ∉ C, c n = 0

namespace Launch
variable (b : Launch)

def raw (p : Lattice) : CVec :=
  if p.2.2 ≠ 0 then 0 else
  if p.1 = 0 then X (b.a p.2.1) else
  if p.1 = 1 then Z (b.c p.2.1) else
  if p.1 = -1 then Z (star (b.c (-p.2.1))) else 0

theorem support (p : Lattice)
    (hp : p ∉ b.A.image H ∪ b.C.image V ∪ b.C.image (fun j => -V j)) :
    b.raw p = 0 := by
  obtain ⟨x,n,z⟩ := p
  simp only [mem_union,not_or] at hp
  by_cases hz : z ≠ 0
  · simp [raw,hz]
  push Not at hz
  subst z
  by_cases h : x = 0
  · subst x
    simp [raw,b.shear n (fun h => hp.1.1 (mem_image.mpr ⟨n,h,rfl⟩))]
  by_cases j : x = 1
  · subst x
    simp [raw,b.vertical n (fun h => hp.1.2 (mem_image.mpr ⟨n,h,rfl⟩))]
  by_cases l : x = -1
  · subst x
    have e : -V (-n) = (-1,n,0) := by simp [V]
    simp [raw,b.vertical (-n) (fun h => hp.2 (mem_image.mpr ⟨-n,h,e⟩))]
  simp [raw,h,j,l]

def state : State := by
  refine ⟨b.raw,⟨?_,?_,?_⟩,?_⟩
  · simp [raw,b.a0]
  · rintro ⟨x,n,z⟩
    ext i
    simp only [raw,Prod.fst_neg,Prod.snd_neg,neg_eq_iff_eq_neg,neg_neg,b.real]
    split_ifs <;> try omega
    all_goals fin_cases i <;> simp [X,Z,conjVec,Matrix.cons_val_two]
  · rintro ⟨x,n,z⟩
    simp only [raw]
    split_ifs <;> simp_all [X,Z,PiLp.inner_apply,freq,Fin.sum_univ_three,Matrix.cons_val_two]
  · apply summable_of_ne_finset_zero (s := b.A.image H ∪ b.C.image V ∪ b.C.image (fun j => -V j))
    intro p hp
    simp [profile,b.support p hp]

@[simp] theorem horizontal (m : ℤ) : b.state.val (H m) = X (b.a m) := by
  change b.raw (H m) = _
  simp [raw,H]

@[simp] theorem row (n : ℤ) : b.state.val (V n) = Z (b.c n) := by
  change b.raw (V n) = _
  simp [raw,V]

def base : Launch := {b with c := fun _ => 0, vertical := by simp}

theorem global : 0 < observable b.state := by
  have planar : Planar b.base.state.val := by
    change Planar b.base.raw
    exact ⟨fun k hk => by simp [raw,hk],fun k => by
      simp only [raw,base]; split_ifs <;> simp [X,Matrix.cons_val_two]⟩
  have gap : Vertical (b.state.val - b.base.state.val) := by
    change Vertical (b.raw - b.base.raw)
    constructor
    · intro k hk; simp [raw,hk]
    · intro k; simp only [Pi.sub_apply,raw,base]; split_ifs <;> simp [Z]
    · intro k; simp only [Pi.sub_apply,raw,base]; split_ifs <;> simp [Z]
  exact observable_pos_of_planar planar ((observable_pos_iff_global _).mpr planar.global) gap

def mask (S : Rows) : Launch where
  A := b.A
  C := b.C
  a m := if H m ∈ S.keys then 0 else b.a m
  c j := if V j ∈ S.keys then 0 else b.c j
  a0 := by simp [b.a0]
  real m := by
    have e : H (-m) = -H m := by simp [H]
    simp [e,S.paired,b.real,apply_ite (star : ℂ → ℂ)]
  shear m hm := by simp [b.shear m hm]
  vertical j hj := by simp [b.vertical j hj]

theorem masked (S : Rows) : (b.mask S).state = omitRows S b.state := by
  apply Subtype.ext
  funext p
  rw [omitRows_apply]
  change (b.mask S).raw p = if _ then 0 else b.raw p
  obtain ⟨x,n,z⟩ := p
  by_cases hz : z ≠ 0
  · simp [raw,hz]
  push Not at hz
  subst z
  by_cases h : x = 0
  · subst x
    by_cases m : ((0,n,0) : Lattice) ∈ S.keys <;> simp [raw,mask,H,m]
  by_cases j : x = 1
  · subst x
    by_cases m : ((1,n,0) : Lattice) ∈ S.keys <;> simp [raw,mask,V,m]
  by_cases l : x = -1
  · subst x
    have e : V (-n) = -(-1,n,0) := by simp [V]
    have g : V (-n) ∈ S.keys ↔ ((-1,n,0) : Lattice) ∈ S.keys := e ▸ S.paired _
    by_cases m : ((-1,n,0) : Lattice) ∈ S.keys <;> simp [raw,mask,g,m]
  simp [raw,h,j,l]

end Launch
end
end APulso.Interference
