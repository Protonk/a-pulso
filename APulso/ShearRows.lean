import APulso.ShearInput

/-! The ordered inputs, gains and moving-pair effects at a shear launch. -/

namespace APulso.Interference
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset
open scoped InnerProductSpace
noncomputable section

theorem gain_neg (u : State) (k : Lattice) : gain u (-k) = gain u k := by
  rw [gain,gain,rowWork,rowWork,u.property.1.2.1,(nonlinear_legal u).2.1,MildState.length_neg]
  simp [conjVec,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,EuclideanSpace.norm_eq]

theorem H_sq (m : ℤ) : length (H m) ^ 2 = (m:ℝ) ^ 2 := by
  simp [H,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]
theorem V_sq (n : ℤ) : length (V n) ^ 2 = 1 + (n:ℝ) ^ 2 := by
  simp [V,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]

namespace Launch
variable (b : Launch)

def term (n j : ℤ) := -Complex.I * b.a (n-j) * b.c j
def load (n : ℤ) := ∑ j ∈ b.C, b.term n j
def speed (n : ℤ) := b.load n - (1 + (n:ℂ)^2) * b.c n

private theorem zero_advect (k p : Lattice) (np : p ≠ H p.2.1) :
    advectTerm b.state.val b.state.val k p = 0 := by
  by_cases hz : (k-p).2.2 = 0
  · have hp : k.2.2 = p.2.2 := sub_eq_zero.mp hz
    have h : inner ℂ (freq (k-p)) (b.raw p) = 0 := by
      have n : p.2.2 ≠ 0 ∨ p.1 ≠ 0 := by
        by_contra! f
        exact np (by ext <;> simp [H,f.2,f.1])
      rcases n with h|h
      · simp [raw,h]
      · simp only [raw,if_neg h]
        split_ifs <;> simp [Z,PiLp.inner_apply,freq,Fin.sum_univ_three,hp,Matrix.cons_val_two]
    change advectTerm b.raw b.raw k p = 0
    simp [advectTerm,h]
  · have off : b.state.val (k-p) = 0 := by change b.raw (k-p) = _; rw [raw,if_pos hz]
    simp [advectTerm,off]

theorem advect_off (k : Lattice) (h : k ≠ V k.2.1) (g : k ≠ -V (-k.2.1))
    (p : Lattice) : advectTerm b.state.val b.state.val k p = 0 := by
  by_cases hp : p = H p.2.1
  · suffices ∀ m, advectTerm b.state.val b.state.val k (H m) = 0 from hp.symm ▸ this _
    intro m
    rw [advectTerm,b.horizontal]
    obtain ⟨x,n,r⟩ := k
    by_cases hr : r = 0
    · subst r
      have l : x ≠ 1 := by intro he; exact h (by simp [V,he])
      have t : x ≠ -1 := by intro he; exact g (by simp [V,he])
      by_cases hx : x = 0
      · simp [X,freq,H,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two,hx]
      have zero : b.state.val ((x,n,0)-H m) = 0 := by
        change b.raw ((x,n,0)-H m) = _
        simp [raw,H,hx,l,t]
      rw [zero,smul_zero]
    · have zero : b.state.val ((x,n,r)-H m) = 0 := by
        change b.raw ((x,n,r)-H m) = _
        simp [raw,H,hr]
      rw [zero,smul_zero]
  exact b.zero_advect k p hp

theorem load_off (k : Lattice) (h : k ≠ V k.2.1) (g : k ≠ -V (-k.2.1)) :
    bilinear b.state.val b.state.val k = 0 := by
  simp [bilinear,b.advect_off k h g,projection]

theorem term_at (n j : ℤ) : incoming b.state (V n) (V j) = Z (b.term n j) := by
  have h : V n - V j = H (n-j) := by simp [V,H]
  rw [incoming,advectTerm,sub_sub_cancel,h,b.horizontal,b.row]
  ext i
  fin_cases i <;> simp [term,projection,X,Z,V,freq,PiLp.inner_apply,Fin.sum_univ_three,
    Matrix.cons_val_two,smul_eq_mul]

theorem incoming_outside (n : ℤ) (p : Lattice) (hp : p ∉ b.C.image V) :
    incoming b.state (V n) p = 0 := by
  by_cases h : V n - p = H (V n - p).2.1
  · have shape : p = V p.2.1 := by
      suffices e : V n - p = V n - V p.2.1 from sub_right_injective e
      rw [h]
      simp [H,V]
    have c0 := b.vertical p.2.1 (fun f => hp (mem_image.mpr ⟨_,f,shape.symm⟩))
    rw [shape,b.term_at]
    simp [term,c0]
  · rw [incoming,b.zero_advect _ _ h]
    simp [projection]

theorem load_eq (n : ℤ) :
    bilinear b.state.val b.state.val (V n) = Z (b.load n) := by
  rw [← (incoming_sum b.state (V n)).tsum_eq,tsum_eq_sum (b.incoming_outside n),
    sum_image (by intro x _ y _ h; simpa [V] using h)]
  simp_rw [b.term_at]
  unfold load
  induction b.C using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [sum_insert hj,sum_insert hj,ih]
    ext i
    fin_cases i <;> simp [Z,Matrix.cons_val_two]

theorem speed_eq (n : ℤ) : vectorField 1 b.state.val (V n) = Z (b.speed n) := by
  rw [vectorField,one_smul,PeriodicStability.laplacian,b.load_eq,V_sq,b.row]
  ext i
  fin_cases i <;> simp [Z,speed,Matrix.cons_val_two,Complex.real_smul,sub_eq_add_neg,add_comm]
  ring

theorem gain_H (m : ℤ) : gain b.state (H m) = -(m:ℝ)^2 * ‖b.a m‖ ^ 2 := by
  rw [gain,rowWork,b.load_off _ (by simp [H,V]) (by simp [H,V]),H_sq,b.horizontal,X_norm]
  simp

theorem gain_V (n : ℤ) :
    gain b.state (V n) = (star (b.c n) * b.load n).re - (1 + (n:ℝ)^2) * ‖b.c n‖ ^ 2 := by
  rw [gain,rowWork,b.load_eq,b.row,Z_inner,V_sq,Z_norm]

end Launch
end
end APulso.Interference
