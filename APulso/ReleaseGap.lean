import APulso.CommonForce
import APulso.Negative

/-! Compare a forced arc with an unforced reference on a common attained
interval. The forced term is charged in the inverse-length Wiener norm. -/

namespace APulso.Release
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set MeasureTheory
noncomputable section

variable {u v : ℝ → State} {g : ℝ → State} {s t : ℝ}

theorem increment (hu : Arc u (fun x => (g x).val) s t)
    (hv : Arc v (fun _ => 0) s t) (st : s ≤ t)
    (cr : ContinuousOn (fun x => minusOne (g x).val) (Icc s t)) :
    let w := fun x => (u x).val - (v x).val
    minusOne (w t) + (∫ x in s..t, plusOne (w x)) ≤ minusOne (w s) +
      ∫ x in s..t, wiener (v x).val * wiener (w x) +
        wiener (w x)^2 / 2 + minusOne (g x).val := by
  let w := fun x => (u x).val - (v x).val
  let force := fun x k => bilinear (u x).val (u x).val k -
    bilinear (v x).val (v x).val k + (g x).val k
  let price := fun x => wiener (v x).val * wiener (w x) +
    wiener (w x)^2/2 + minusOne (g x).val
  have dc := Toromi.Lifetime.difference_cont hu.regular hv.regular
  have dm := Toromi.Lifetime.difference_masses hu.regular hv.regular
  have cw (k : Lattice) : ContinuousOn (fun x => w x k) (Icc s t) := by
    let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
    apply (read.continuous.comp_continuousOn dc).congr
    intro x hx
    exact (PeriodicL2.unweight_modes (stateDifference (u x) (v x)).property.1.1
      (fun _ => rfl) k).symm
  have refm := path_masses hv.regular (fun x _ => (v x).property.1.1) (fun _ _ _ => rfl)
  have price_cont : ContinuousOn price (Icc s t) := by
    exact ((refm.2.1.mul dm.2.1).add ((dm.2.1.pow 2).div_const 2)).add cr
  have xs (x : ℝ) := summable_masses (stateDifference (u x) (v x)).property.1.1
    (lower_order (stateDifference (u x) (v x)).property.1.1 (by decide : 3 ≤ 5)
      (stateDifference (u x) (v x)).property.2)
  apply integrated_wiener (w := w) (force := force) st cw price_cont
    (fun x _ => (xs x).1) (fun x _ => (xs x).2.2) dm.2.2
  · intro x hx k
    convert! (hu.equation x hx k).sub (hv.equation x hx k) using 1
    simp only [w,force,Pi.sub_apply,vectorField,PeriodicStability.laplacian,
      smul_sub,one_smul,Pi.zero_apply]
    abel
  · intro x _ S
    let n := fun k => bilinear (u x).val (u x).val k - bilinear (v x).val (v x).val k
    have row (k : Lattice) : negativeRow (force x) k ≤
        negativeRow n k + negativeRow (g x).val k := by
      simp only [force,n,negativeRow,← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le ..) (inv_nonneg.mpr (norm_nonneg _))
    have nl := wiener_difference (u x) (v x)
    apply (Finset.sum_le_sum (fun k _ => row k)).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add ((nl.1.sum_le_tsum S (fun _ _ =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).trans nl.2)
      (NegativeBound.state (g x) S)

/-- Add a multiple of the gap increment before integrating. The
dissipation pays for the entire term from the squared difference. -/
private theorem density {θ c a b y z r : ℝ} (pos : 0 < θ) (ec : c = 1 - θ/2)
    (cp : 0 < c) (hi : y^2 ≤ θ*z) (hg : |b-a| ≤ y) :
    b^2 + 4*θ/c * (a*y + y^2/2 + r - z) ≤
      (2 + 2*θ^2/c^2) * a^2 + 4*θ/c * r := by
  have gap : b^2 ≤ 2*a^2 + 2*y^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hg 2
    rw [sq_abs] at h
    nlinarith only [h,sq_nonneg (b-2*a)]
  have core : 2*c*a*y ≤ c^2*z + θ*a^2 := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg c),sq_nonneg (c*y-θ*a)]
  have help : 2*c*(a*y + y^2/2 + r - z) ≤ θ*a^2 + 2*c*r - c^2*z := by
    have id : 2*c*z = 2*c^2*z + c*θ*z := by rw [ec]; ring
    linarith only [core,id,mul_le_mul_of_nonneg_left hi cp.le]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left gap (sq_nonneg c),
    mul_le_mul_of_nonneg_left hi (sq_nonneg c),mul_le_mul_of_nonneg_left help pos.le]

/-- A single cap below two controls the forced action in terms of the
coast action and the integrated force size on the common interval. -/
theorem action (hu : Arc u (fun x => (g x).val) s t)
    (hv : Arc v (fun _ => 0) s t) (st : s ≤ t)
    (cr : ContinuousOn (fun x => minusOne (g x).val) (Icc s t))
    (init : u s = v s) {θ I R : ℝ} (pos : 0 < θ) (lt : θ < 2)
    (cap : ∀ x ∈ Icc s t, minusOne ((u x).val - (v x).val) ≤ θ)
    (hI : (∫ x in s..t, wiener (v x).val ^ 2) ≤ I)
    (hR : (∫ x in s..t, minusOne (g x).val) ≤ R) :
    (∫ x in s..t, wiener (u x).val ^ 2) ≤
      (2 + 2 * θ ^ 2 / (1 - θ / 2) ^ 2) * I +
        4 * θ / (1 - θ / 2) * R := by
  let w := fun x => (u x).val - (v x).val
  let a x := wiener (v x).val
  let b x := wiener (u x).val
  let r x := minusOne (g x).val
  let y x := wiener (w x)
  let z x := plusOne (w x)
  let f x := a x * y x + y x ^ 2 / 2 + r x
  let c := 1 - θ/2
  let C := 4*θ/c
  let B := 2 + 2*θ^2/c^2
  have cp : 0 < c := by unfold c; linarith only [lt]
  have nC : 0 ≤ C := by unfold C; positivity
  have nB : 0 ≤ B := by unfold B; positivity
  have ca : ContinuousOn a (Icc s t) := (path_masses hv.regular
    (fun x _ => (v x).property.1.1) (fun _ _ _ => rfl)).2.1
  have cb : ContinuousOn b (Icc s t) := (path_masses hu.regular
    (fun x _ => (u x).property.1.1) (fun _ _ _ => rfl)).2.1
  have dm := difference_masses hu.regular hv.regular
  have cf : ContinuousOn f (Icc s t) :=
    ((ca.mul dm.2.1).add ((dm.2.1.pow 2).div_const 2)).add cr
  have iF := cf.intervalIntegrable_of_Icc st (μ := volume)
  have iz : IntervalIntegrable z volume s t := dm.2.2.intervalIntegrable_of_Icc st
  have ia : IntervalIntegrable (fun x => a x ^ 2) volume s t := (ca.pow 2).intervalIntegrable_of_Icc st (μ := volume)
  have ib : IntervalIntegrable (fun x => b x ^ 2) volume s t := (cb.pow 2).intervalIntegrable_of_Icc st (μ := volume)
  have ir : IntervalIntegrable r volume s t := cr.intervalIntegrable_of_Icc st
  have gain : 0 ≤ ∫ x in s..t, f x - z x := by
    rw [intervalIntegral.integral_sub iF iz,sub_nonneg]
    have h := increment hu hv st cr
    dsimp only at h
    rw [init,sub_self,show minusOne 0 = 0 by simp [minusOne,negativeRow],zero_add] at h
    exact (le_add_of_nonneg_left (minusOne_nonneg _)).trans h
  have bound : (∫ x in s..t, b x^2 + C * (f x - z x)) ≤
      ∫ x in s..t, B * a x^2 + C * r x := by
    apply intervalIntegral.integral_mono_on st (ib.add ((iF.sub iz).const_mul C))
      ((ia.const_mul B).add (ir.const_mul C))
    intro x hx
    have nz : 0 ≤ z x :=
      tsum_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    have hi := (wiener_interpolation (stateDifference (u x) (v x))).trans
      (mul_le_mul_of_nonneg_right (cap x hx) nz)
    exact density pos rfl cp hi (wiener_gap (u x) (v x))
  erw [intervalIntegral.integral_add ib ((iF.sub iz).const_mul C),
    intervalIntegral.integral_add (ia.const_mul B) (ir.const_mul C),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at bound
  exact (le_add_of_nonneg_right (mul_nonneg nC gain)).trans
    (bound.trans (add_le_add (mul_le_mul_of_nonneg_left hI nB) (mul_le_mul_of_nonneg_left hR nC)))

end
end APulso.Release
