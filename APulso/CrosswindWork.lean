import APulso.CrosswindComparison

/-! The change in our measured comparison is exactly the change
in an ordered term of the Navier–Stokes work balance. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open APulso.Interference APulso.Brocot
open scoped InnerProductSpace
noncomputable section

def incomingWork (α a : ℂ) (t : ℝ) :=
  orderedWork (PeriodicIVP.flow.value (state α a) t) (V 0) target

theorem part (α a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    incomingWork α a t = incomingWork 0 a t + effect α a t := by
  have x (k : Lattice) : run α a t k 0 = run 0 a t k 0 :=
    sub_eq_zero.mp ((vertical α a ht).first k)
  have y (k : Lattice) : run α a t k 1 = run 0 a t k 1 :=
    sub_eq_zero.mp ((vertical α a ht).second k)
  have z (k : Lattice) : run 0 a t k 2 = 0 := (base a ht).flat k
  have orth : run 0 a t (H 1) 1 = 0 := by
    have h := (PeriodicIVP.flow.value (state 0 a) t).property.1.2.2 (H 1)
    simpa [H,freq,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two,run] using h
  rw [incomingWork,incomingWork,orderedWork_eq,orderedWork_eq,effect,Sobolev.work,Sobolev.work,
    show V 0 - target = H 1 from rfl]
  change (-Complex.I * inner ℂ (freq target) (run α a t (H 1)) *
      inner ℂ (run α a t (V 0)) (run α a t target)).re =
    (-Complex.I * inner ℂ (freq target) (run 0 a t (H 1)) *
      inner ℂ (run 0 a t (V 0)) (run 0 a t target)).re + _
  have freqT : freq target = WithLp.toLp 2 (![1,-1,0] : Fin 3 → ℂ) := by
    norm_num [target,freq]
  simp [freqT,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,Matrix.cons_val_two,
    x,y,z,orth,Complex.mul_re,Complex.mul_im]
  ring

theorem comparison (a : ℂ) (r s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    disclosure a r s t =
      (incomingWork (1+r*Complex.I) a t - incomingWork (1+s*Complex.I) a t) -
      (incomingWork (r*Complex.I) a t - incomingWork (s*Complex.I) a t) := by
  rw [part _ _ ht,part (1+s*Complex.I) _ ht,part (r*Complex.I) _ ht,part (s*Complex.I) _ ht,
    add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  rfl

end
end APulso.Crosswind
