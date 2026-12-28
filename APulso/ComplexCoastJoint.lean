import APulso.ComplexCoast
import APulso.ContactSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Joint continuity in the launch and the clock. Each finite term uses
only finitely many coordinates. A single bound on their absolute values
controls the remaining terms uniformly on a finite time interval. -/

namespace APulso.Interference.Cosine.ComplexCoast
open APulso.Slice Complex Set
noncomputable section

theorem term_joint (n : ℕ) (j : ℤ) :
    Continuous (fun q : (ℤ → ℂ) × ℝ => term q.1 n j q.2) := by
  induction n generalizing j with
  | zero =>
    simp only [term]
    exact Continuous.mul (by fun_prop) ((continuous_apply j).comp continuous_fst)
  | succ n ih =>
    let f := fun (c : ℤ → ℂ) (t : ℝ) => source j (term c n) t
    have cf : Continuous f.uncurry := by
      unfold f Function.uncurry source gust
      exact Continuous.mul (by fun_prop)
        (Continuous.mul (by fun_prop) ((ih (j-1)).add (ih (j+1))))
    simp only [term,wedgeIntegral,zero_re,zero_im,ofReal_re,ofReal_im,ofReal_zero,zero_mul,
      add_zero,intervalIntegral.integral_same,smul_zero]
    exact Continuous.mul (by fun_prop)
      (intervalIntegral.continuous_parametric_primitive_of_continuous cf)

theorem row_joint (M T : ℝ) (j : ℤ) :
    ContinuousOn (fun q : (ℤ → ℂ) × ℝ => row q.1 j q.2)
      ({c : ℤ → ℂ | ∀ i, ‖c i‖ ≤ M} ×ˢ Icc 0 T) := by
  have s : Summable (major M (T+1)) := (Real.summable_pow_div_factorial (2*(T+1))).mul_left M
  apply continuousOn_tsum (fun n => (term_joint n j).continuousOn) s
  intro n q h
  apply on_disk h.1 j n (s := q.2) h.2.1
  rw [norm_real,Real.norm_of_nonneg h.2.1]
  exact h.2.2.trans_lt (lt_add_one T)

theorem order_joint (M T : ℝ) (n : ℕ) :
    ContinuousOn (fun q : (ℤ → ℂ) × ℝ => Contact.order (fun j (t : ℝ) => row q.1 j t) n q.2)
      ({c : ℤ → ℂ | ∀ i, ‖c i‖ ≤ M} ×ˢ Icc 0 T) := by
  let U := {c : ℤ → ℂ | ∀ i, ‖c i‖ ≤ M} ×ˢ Icc 0 T
  let z := fun c j (t : ℝ) => row c j t
  have layer (m : ℕ) (μ : ℝ) (j : ℤ) :
      ContinuousOn (fun q => Contact.layer (z q.1) m μ j q.2) U := by
    induction m generalizing μ j with
    | zero =>
      simp only [Contact.layer,Chain.layer]
      exact ContinuousOn.mul (by fun_prop) (row_joint M T j)
    | succ m ih =>
      simp only [Contact.layer,Chain.layer]
      exact ((ih μ j).const_mul _).add (((ih _ (j-1)).add (ih _ (j+1))).const_mul _)
  have terms (m i j : ℕ) :
      ContinuousOn (fun q => Contact.terms (z q.1) m i j q.2) U := by
    induction m generalizing i j with
    | zero =>
      exact continuous_re.comp_continuousOn
        ((layer i (-1) 0).star.mul ((layer j 0 (-1)).const_mul (-I)))
    | succ m ih => exact (ih (i+1) j).add (ih i (j+1))
  exact terms n 0 0

end
end APulso.Interference.Cosine.ComplexCoast
