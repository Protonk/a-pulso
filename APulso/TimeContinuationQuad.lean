import Toromi.H3Product
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Keep the derivative on the output frequency. This formula agrees with
Toromi on solenoidal data and can be iterated on arbitrary complex arrays. -/

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set
open scoped InnerProductSpace
noncomputable section

private def term (k : Lattice) (x y : CVec) :=
  (-Complex.I * inner ℂ (freq k) x) • y

def quad (u : Coeffs) (k : Lattice) :=
  projection k (∑' p, term k (u p) (u (k-p)))

theorem quad_eq {u : Coeffs} (sol : ∀ p, inner ℂ (freq p) (u p) = 0) (k : Lattice) :
    quad u k = bilinear u u k := by
  apply congrArg (projection k)
  apply tsum_congr
  intro p
  have h : freq (k-p) = freq k - freq p := by
    ext j
    fin_cases j <;> simp [freq]
  rw [advectTerm,h,inner_sub_left,sol p,sub_zero]
  rfl

variable {u v : Coeffs} {M : Lattice → ℝ}

private theorem term_bound (k : Lattice) (x y : CVec) :
    ‖term k x y‖ ≤ length k * (‖x‖ * ‖y‖) := by
  have hf : ‖freq k‖ = length k := by
    simp [length,EuclideanSpace.norm_eq,vector,freq,Fin.sum_univ_three,Complex.norm_intCast]
  rw [term,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,←mul_assoc,←hf]
  exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)

private theorem product_sum (hm : Summable M) (k : Lattice) :
    Summable (fun p => length k * (M p * M (k-p))) := by
  apply Summable.mul_left
  have h := hm.norm.mul_of_nonneg hm.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply Summable.of_norm
  simp_rw [norm_mul]
  exact h.comp_injective (i := fun p => (p,k-p)) (fun p q e => congrArg Prod.fst e)

private theorem major (hu : ∀ p, ‖u p‖ ≤ M p) (k p : Lattice) :
    ‖term k (u p) (u (k-p))‖ ≤ length k * (M p * M (k-p)) :=
  (term_bound _ _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hu _) (hu _) (norm_nonneg _) ((norm_nonneg _).trans (hu _))) (norm_nonneg _))

/-- Split any submultiplicative weight at least one between the two input
rows. The derivative remains on the output. -/
theorem weighted_quad_bound {w : Lattice → ℝ} (hw : ∀ k, 1 ≤ w k)
    (split : ∀ k p, w k ≤ w p * w (k-p))
    (hm : Summable M) (hu : ∀ k, w k * ‖u k‖ ≤ M k) (k : Lattice) :
    w k * ‖quad u k‖ ≤ length k * ∑' p, M p * M (k-p) := by
  have unweighted (p) := (le_mul_of_one_le_left (norm_nonneg _) (hw p)).trans (hu p)
  have nn (p) := zero_le_one.trans (hw p)
  have bound (p) : w k * ‖term k (u p) (u (k-p))‖ ≤ length k * (M p * M (k-p)) := by
    refine (mul_le_mul_of_nonneg_left (term_bound ..) (nn k)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (split k p) (by positivity)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hu _) (hu _) (mul_nonneg (nn _) (norm_nonneg _))
      ((norm_nonneg _).trans (unweighted _))
  have h := product_sum hm k
  have g := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (major unweighted k) h
  refine (mul_le_mul_of_nonneg_left ((LocalH3.projection_norm k _).trans
    (norm_tsum_le_tsum_norm g)) (nn k)).trans ?_
  rw [←tsum_mul_left, ←tsum_mul_left]
  exact (g.mul_left _).tsum_le_tsum bound h

theorem quad_bound (hm : Summable M) (hu : ∀ k, ‖u k‖ ≤ M k) (k : Lattice) :
    ‖quad u k‖ ≤ length k * ∑' p, M p * M (k-p) := by
  simpa using weighted_quad_bound (w := fun _ => 1) (u := u) (fun _ => le_rfl)
    (by simp) hm (by simpa only [one_mul] using hu) k

theorem quad_diff {D : ℝ} (hm : Summable M) (hu : ∀ k, ‖u k‖ ≤ M k)
    (hv : ∀ k, ‖v k‖ ≤ M k) (hd : ∀ k, ‖u k - v k‖ ≤ D) (k : Lattice) :
    ‖quad u k - quad v k‖ ≤ length k * (2 * (∑' p, M p) * D) := by
  have point (p : Lattice) :
      ‖term k (u p) (u (k-p)) - term k (v p) (v (k-p))‖ ≤
        length k * ((M p + M (k-p)) * D) := by
    rw [show term k (u p) (u (k-p)) - term k (v p) (v (k-p)) =
        term k (u p) (u (k-p) - v (k-p)) + term k (u p - v p) (v (k-p)) by
          simp only [term,inner_sub_right,mul_sub,sub_smul,smul_sub]; abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add (term_bound _ _ _) (term_bound _ _ _)).trans
    rw [←mul_add,add_mul,mul_comm ‖u p - v p‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact add_le_add
      (mul_le_mul (hu _) (hd _) (norm_nonneg _) ((norm_nonneg _).trans (hu _)))
      (mul_le_mul (hv _) (hd _) (norm_nonneg _) ((norm_nonneg _).trans (hv _)))
  have flip : Summable (fun p => M (k-p)) := (Equiv.subLeft k).summable_iff.mpr hm
  have h := ((hm.add flip).mul_right D).mul_left (length k)
  have g := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) point h
  have proj (x y : CVec) : projection k x - projection k y = projection k (x-y) := by
    simp only [projection,inner_sub_right,sub_div,sub_smul]
    abel
  rw [quad,quad,proj,←(show Summable (fun p => term k (u p) (u (k-p))) from
    (product_sum hm k).of_norm_bounded (major hu k)).tsum_sub
      ((product_sum hm k).of_norm_bounded (major hv k))]
  apply (LocalH3.projection_norm k _).trans
  apply (norm_tsum_le_tsum_norm g).trans
  apply (g.tsum_le_tsum point h).trans_eq
  rw [tsum_mul_left,tsum_mul_right,hm.tsum_add flip]
  have f : ∑' p, M (k-p) = ∑' p, M p := (Equiv.subLeft k).tsum_eq M
  rw [f,two_mul]

theorem quad_continuous {X : Type*} [TopologicalSpace X] {S : Set X} {u : X → Coeffs}
    (hm : Summable M) (hu : ∀ z ∈ S, ∀ k, ‖u z k‖ ≤ M k)
    (hc : ∀ k, ContinuousOn (fun z => u z k) S) (k : Lattice) :
    ContinuousOn (fun z => quad (u z) k) S := by
  have c := continuousOn_tsum (f := fun p z => term k (u z p) (u z (k-p)))
    (s := S) (fun p => ((continuousOn_const (c := -Complex.I)).mul
      ((continuousOn_const (c := freq k)).inner (𝕜 := ℂ) (hc p))).smul (hc (k-p))) (product_sum hm k) (fun p z h => major (hu z h) k p)
  exact c.sub ((((continuousOn_const (c := freq k)).inner (𝕜 := ℂ) c).div_const
    ((length k : ℂ)^2)).smul (continuousOn_const (c := freq k)))

theorem quad_analytic {S : Set ℂ} {u : ℂ → Coeffs} (hm : Summable M)
    (hu : ∀ z ∈ S, ∀ k, ‖u z k‖ ≤ M k)
    (hd : ∀ k, DifferentiableOn ℂ (fun z => u z k) S) (hs : IsOpen S) (k : Lattice) :
    DifferentiableOn ℂ (fun z => quad (u z) k) S := by
  have d := (innerSL ℂ (freq k)).differentiable
  have c := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun p z => term k (u z p) (u z (k-p))) (product_sum hm k)
    (fun p => (differentiableOn_const _ |>.mul (d.comp_differentiableOn (hd p))).smul
      (hd (k-p))) hs (fun p z h => major (hu z h) k p)
  exact c.sub (((d.comp_differentiableOn c).div_const _).smul (differentiableOn_const _))

end
end APulso.TimeContinuation
