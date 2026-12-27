import APulso.StillStart
import APulso.PlanarCoast
import APulso.BrocotSpectrum

/-! A pair of global periodic data with the same initial closed products
through an arbitrary order. Closing means that the frequencies sum to
zero, as in a spatial average with a common translated origin. -/

namespace APulso.Phase
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Slice
noncomputable section

def datum (m : ℕ) (s : ℂ) : State :=
  addKick (wind one_pos 2) (addKick
    (Wave.harmonic (oblique one_pos 1 0) (1/2))
    (Wave.harmonic (oblique one_pos 1 m) (s * Complex.I^m / 2)))

theorem gap (m : ℕ) (s : ℂ) :
    Vertical ((datum m s).val - (wind one_pos 2).val) := by
  rw [datum,addKick,add_sub_cancel_left]
  exact (oblique_vertical _ _ _ _).add (oblique_vertical _ _ _ _)

theorem global (m : ℕ) (s : ℂ) : 0 < observable (datum m s) := by
  have p : Planar (wind one_pos 2).val := ⟨wind_plane _ _,wind_flat _ _⟩
  exact observable_pos_of_planar p ((observable_pos_iff_global _).mpr p.global) (gap m s)

abbrev Letter := Lattice × Fin 3

def product (v : State) (w : List Letter) : ℂ :=
  (w.map fun p => v.val p.1 p.2).prod

def Closed (w : List Letter) : Prop := (w.map Prod.fst).sum = 0

private def charge : Lattice →+ ℤ where
  toFun k := k.1 + k.2.1
  map_zero' := by simp
  map_add' := by intros; simp; ring

variable {m : ℕ}

private theorem sign (hm : 0 < m) (k : Lattice) :
    ((datum m 1).val k = 0 ∧ (datum m (-1)).val k = 0) ∨
    ∃ d : ℤ, (datum m 1).val k = ((-1:ℂ)^d) • (datum m (-1)).val k ∧
      |((m:ℤ)+1)*d - charge k| + |d| ≤ 1 := by
  let p := oblique (K := 1) one_pos 1 m
  let q := oblique (K := 1) one_pos 1 0
  let h := horizontal (N := 1) one_pos
  by_cases hit : k ∈ ({p.k,-p.k} : Finset Lattice)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with rfl|rfl
    · refine Or.inr ⟨1,?_,?_⟩
      · simp [datum,addKick,wind,Wave.cosine,Wave.harmonic,Wave.rows,oblique,horizontal,
          key,p,Prod.ext_iff,hm.ne',neg_div]
      · simp [charge,p,oblique,key]; ring
    · refine Or.inr ⟨-1,?_,?_⟩
      · simp [datum,addKick,wind,Wave.cosine,Wave.harmonic,Wave.rows,oblique,horizontal,
          key,p,Prod.ext_iff,hm.ne',neg_div]
      · simp [charge,p,oblique,key]
  have off (s : ℂ) : (datum m s).val k =
      (wind one_pos 2).val k + Wave.rows q (1/2) k := by
    change _ + (_ + Wave.rows p _ k) = _
    rw [Wave.rows_off _ _ hit,add_zero]
    rfl
  rw [off,off]
  by_cases low : k ∈ ({h.k,-h.k,q.k,-q.k} : Finset Lattice)
  · refine Or.inr ⟨0,by simp,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at low
    rcases low with rfl|rfl|rfl|rfl <;> norm_num [charge,q,h,oblique,horizontal,key]
  · have a : (wind one_pos 2).val k = 0 :=
      Wave.rows_off h _ (by simp only [Finset.mem_insert,Finset.mem_singleton] at *; tauto)
    have b : Wave.rows q (1/2) k = 0 :=
      Wave.rows_off q _ (by simp only [Finset.mem_insert,Finset.mem_singleton] at *; tauto)
    exact Or.inl (by rw [a,b,add_zero]; trivial)

theorem row_norm (hm : 0 < m) (k : Lattice) :
    ‖(datum m 1).val k‖ = ‖(datum m (-1)).val k‖ := by
  rcases sign hm k with ⟨a,b⟩|⟨d,h,_⟩
  · rw [a,b]
  rw [h,norm_smul,norm_zpow]
  simp

theorem same_tree (hm : 0 < m) (n : ℕ) :
    Brocot.Q n (datum m 1) = Brocot.Q n (datum m (-1)) := by
  unfold Brocot.Q Brocot.meter
  simp_rw [row_norm hm]

private theorem signs (hm : 0 < m) (w : List Letter) :
    (product (datum m 1) w = 0 ∧ product (datum m (-1)) w = 0) ∨
    ∃ d : ℤ, product (datum m 1) w = (-1:ℂ)^d * product (datum m (-1)) w ∧
      |((m:ℤ)+1)*d - charge (w.map Prod.fst).sum| + |d| ≤ (w.length:ℤ) := by
  induction w with
  | nil => exact Or.inr ⟨0,by simp [product],by simp⟩
  | cons p w ih =>
    simp only [product,List.map_cons,List.prod_cons,List.sum_cons,map_add,
      List.length_cons,Nat.cast_succ] at *
    rcases sign hm p.1 with ⟨a,b⟩|⟨e,h,he⟩
    · exact Or.inl (by simp [a,b])
    rcases ih with ⟨a,b⟩|⟨d,g,hd⟩
    · exact Or.inl (by simp [a,b])
    refine Or.inr ⟨e+d,?_,?_⟩
    · rw [h,PiLp.smul_apply,smul_eq_mul,g,zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
      ring
    · rw [mul_add,add_sub_add_comm]
      apply (add_le_add (abs_add_le ..) (abs_add_le ..)).trans
      linarith only [he,hd]

/-- Each choice of components and every closed product of at most m+1
rows agrees term by term. No cancellation between products is needed. -/
theorem agree (hm : 0 < m) (w : List Letter) (close : Closed w) (short : w.length ≤ m+1) :
    product (datum m 1) w = product (datum m (-1)) w := by
  rcases signs hm w with ⟨a,b⟩|⟨d,h,hd⟩
  · exact a.trans b.symm
  rw [show (w.map Prod.fst).sum = 0 from close,map_zero,sub_zero,abs_mul,
    abs_of_pos (by omega : (0:ℤ) < (m:ℤ)+1)] at hd
  have z : d = 0 := by
    by_contra ne
    have one : (1:ℤ) ≤ |d| := by have := abs_pos.mpr ne; omega
    have lo := mul_le_mul_of_nonneg_left one (by omega : (0:ℤ) ≤ (m:ℤ)+1)
    omega
  simpa [z] using h

/-- Take the oblique wave once and balance it with the two axial waves. -/
def witness (m : ℕ) : List Letter :=
  ((1,m,0),2) :: ((-1,0,0),2) :: List.replicate m ((0,-1,0),0)

theorem witness_value (hm : 0 < m) (s : ℂ) :
    (witness m).length = m + 2 ∧ Closed (witness m) ∧
      product (datum m s) (witness m) = s * Complex.I ^ m / 4 := by
  refine ⟨by simp [witness],?_,?_⟩
  · simp [Closed,witness,List.map_replicate,List.sum_replicate,Prod.ext_iff]
  · norm_num [product,witness,List.map_replicate,List.prod_replicate,datum,addKick,wind,
      Wave.harmonic,Wave.cosine,Wave.rows,oblique,horizontal,key,Prod.ext_iff,hm.ne',
      show (0:ℤ) ≠ m by omega,map_ofNat,Matrix.cons_val_two]
    ring

/-- Give the reader every closed product, including repeated components. -/
abbrev Record (n : ℕ) := {w : List Letter // Closed w ∧ w.length ≤ n} → ℂ

def record (n : ℕ) (v : State) : Record n := fun w => product v w.val

theorem same (hm : 0 < m) :
    record (m+1) (datum m 1) = record (m+1) (datum m (-1)) :=
  funext fun w => agree hm w.val w.property.1 w.property.2

end
end APulso.Phase
