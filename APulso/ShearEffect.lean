import APulso.ShearRows

/-! In the shear geometry, one further squared input at the recipient
resolves its effect on a named vertical neighbour. -/

namespace APulso.Interference.Launch
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset
open scoped InnerProductSpace
noncomputable section

variable (b : Launch) {n j : ℤ}

private theorem vertical_part {f : Coeffs} (hf : admissible f) {z : ℂ}
    (hz : f (V n) = Z z) : Vertical (pairPart (V n) f) := by
  have atNeg : f (-V n) = Z (star z) := by
    rw [hf.2.1,hz]
    ext i; fin_cases i <;> simp [Z,conjVec,Matrix.cons_val_two]
  have each (p : Lattice) :
      (pairPart (V n) f p) 0 = 0 ∧ (pairPart (V n) f p) 1 = 0 := by
    unfold pairPart
    split
    · rename_i h
      simp only [Rows.pair,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp [hz,atNeg,Z]
    · simp
  refine ⟨?_,fun p => (each p).1,fun p => (each p).2⟩
  intro k hk
  have off : k ∉ (Rows.pair (V n)).keys := by
    simp only [Rows.pair,mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> simp [V] at hk
  simp [pairPart,off]

theorem effect_eq (h : n ≠ j) {f : Coeffs} (hf : admissible f) {z : ℂ}
    (hz : f (V n) = Z z) :
    effect b.state (V n) f (V j) = -(star (b.term n j) * z).re := by
  have off : V j ∉ (Rows.pair (V n)).keys := by
    simp [Rows.pair,V,Ne.symm h]
  have plane (p : Lattice) (hp : p.2.2 ≠ 0) : b.state.val p = 0 := by
    change b.raw p = _
    rw [raw,if_pos hp]
  have away (p : Lattice) (hp : p ≠ H (j-n)) :
      advectTerm b.state.val (pairPart (V n) f) (V j) p = 0 := by
    by_cases t : V j - p ∈ (Rows.pair (V n)).keys
    · simp only [Rows.pair,mem_insert,mem_singleton] at t
      rcases t with e|e
      · exact (hp (by rw [← sub_sub_cancel (V j) p,e]; simp [V,H])).elim
      · have z0 : b.state.val p = 0 := by
          change b.raw p = _
          rw [← sub_sub_cancel (V j) p,e]
          norm_num [raw,V]
        simp [advectTerm,z0]
    · simp [advectTerm,pairPart,t]
  have r : bilinear b.state.val (pairPart (V n) f) (V j) =
      Z (-Complex.I * b.a (j-n) * z) := by
    rw [bilinear,tsum_eq_single _ away,advectTerm,
      show V j - H (j-n) = V n by simp [V,H],b.horizontal,pairPart,
      if_pos (by simp [Rows.pair]),hz]
    ext i
    fin_cases i <;> simp [projection,X,Z,V,freq,PiLp.inner_apply,Fin.sum_univ_three,
      Matrix.cons_val_two,smul_eq_mul]
  rw [effect,if_neg off,(vertical_part hf hz).bilinear_zero plane,Pi.zero_apply,
    zero_add,r,b.row,Z_inner,term,← neg_sub n j,b.real]
  simp
  ring

theorem motion_eq (h : n ≠ j) :
    motionEffect b.state (V n) (V j) =
      -(star (b.term n j) * b.speed n).re :=
  b.effect_eq h (field_legal _) (b.speed_eq n)

theorem removal_eq (h : n ≠ j) :
    outsideReceipt (Rows.pair (V n)) b.state (V j) =
      (star (b.term n j) * b.c n).re := by
  have e := b.effect_eq h b.state.property.1 (b.row n)
  rw [effect_presence] at e
  exact neg_injective e

theorem load_without (n j : ℤ) :
    (b.mask (Rows.pair (V j))).load n = b.load n - b.term n j := by
  have term_iff (i : ℤ) :
      (b.mask (Rows.pair (V j))).term n i =
        b.term n i - if j = i then b.term n j else 0 := by
    by_cases e : j = i
    · subst i; simp [term,mask,Rows.pair,H,V]
    · simp [term,mask,Rows.pair,H,V,e,Ne.symm e]
  simp only [load,show (b.mask (Rows.pair (V j))).C = b.C from rfl,term_iff,
    sum_sub_distrib,sum_ite_eq]
  split
  · rfl
  · simp [term,b.vertical _ ‹_›]

/-- Measure the input again at n after deleting j. The sign convention
for the old removal test is edited minus original at the observer. -/
theorem recover (h : n ≠ j) :
    2 * motionEffect b.state (V n) (V j) =
      ‖(b.mask (Rows.pair (V j))).load n‖ ^ 2 - ‖b.load n‖ ^ 2 -
      ‖b.a (n-j)‖ ^ 2 * ‖b.c j‖ ^ 2 +
      2 * (1 + (n:ℝ)^2) * outsideReceipt (Rows.pair (V n)) b.state (V j) := by
  have a : ‖b.term n j‖ ^ 2 = ‖b.a (n-j)‖ ^ 2 * ‖b.c j‖ ^ 2 := by
    simp [term,mul_pow]
  rw [b.motion_eq h,b.removal_eq h,b.load_without,norm_sub_sq (𝕜 := ℂ),a,
    RCLike.re_to_complex,← inner_conj_symm,Complex.conj_re,RCLike.inner_apply,mul_comm (b.load n)]
  simp [speed,Complex.mul_re,Complex.mul_im,pow_two]
  ring

end
end APulso.Interference.Launch
