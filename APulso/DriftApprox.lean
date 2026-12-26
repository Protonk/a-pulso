import APulso.DampedStep
import APulso.CarryScalar

/-! Approximate the square-root drift with an error independent of
the state, including at a sign change. -/

namespace APulso.Feedback
open Set Real
noncomputable section

private def root (η x : ℝ) := √(max x 0 + η^2)

private theorem root_near {η : ℝ} (h : 0 < η) (x : ℝ) :
    |root η x - √x| ≤ η := by
  have old : √(max x 0) = √x := by
    rcases le_total 0 x with pos|neg
    · rw [max_eq_left pos]
    rw [max_eq_right neg,sqrt_zero,sqrt_eq_zero_of_nonpos neg]
  rw [← old, root, abs_sub_le_iff]
  have low := Real.sqrt_nonneg (max x 0)
  constructor
  · apply sub_le_iff_le_add.mpr
    apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    nlinarith [sq_sqrt (le_max_right x 0)]
  · exact (sub_nonpos.mpr (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg η)))).trans h.le

private theorem root_step {η x y : ℝ} (h : 0 < η) (xy : x ≤ y) :
    0 ≤ root η y - root η x ∧ root η y - root η x ≤ (y-x)/η := by
  have p : 0 ≤ root η y - root η x := sub_nonneg.mpr
    (sqrt_le_sqrt (add_le_add_left (max_le_max xy le_rfl) _))
  refine ⟨p,(le_div_iff₀ h).mpr ?_⟩
  have low : η ≤ root η x :=
    (sqrt_sq h.le).symm.le.trans (sqrt_le_sqrt (le_add_of_nonneg_left (le_max_right x 0)))
  apply (mul_le_mul_of_nonneg_left
    (low.trans (le_add_of_nonneg_left (show 0 ≤ root η y from sqrt_nonneg _))) p).trans
  rw [mul_comm,← sq_sub_sq]
  unfold root
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
  rcases le_total x 0 with h|h
  · rw [max_eq_right h]
    rcases le_total y 0 with k|k
    · rw [max_eq_right k]; linarith
    rw [max_eq_left k]; linarith
  rw [max_eq_left h,max_eq_left (h.trans xy)]
  linarith

private def regularized (η x : ℝ) := 2 * (root η (-x) - root η x)

private theorem gain {η : ℝ} (h : 0 < η) (x y : ℝ) :
    |(4/η*x+regularized η x) - (4/η*y+regularized η y)| ≤ 4/η*|x-y| := by
  suffices ordered : ∀ u v : ℝ, v ≤ u →
      |(4/η*u+regularized η u) - (4/η*v+regularized η v)| ≤ 4/η*|u-v| by
    rcases le_total y x with l|l
    · exact ordered _ _ l
    rw [abs_sub_comm,abs_sub_comm x]
    exact ordered _ _ l
  intro u v l
  rw [abs_of_nonneg (sub_nonneg.mpr l), abs_le, regularized, regularized]
  have h₁ := root_step h l
  have h₂ := root_step h (neg_le_neg l)
  simp only [div_eq_mul_inv] at *
  constructor <;> nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2,
    mul_nonneg (sub_nonneg.mpr l) (inv_nonneg.mpr h.le)]

/-- Approximate the forced scalar ODE with an arbitrarily small
uniform additive error on the whole requested interval. -/
theorem approximate_drift {s H δ : ℝ} {r : ℝ → ℝ} (st : s ≤ H)
    (cr : Continuous r) (c : ℝ) (small : 0 < δ) :
    ∃ a e : ℝ → ℝ, Continuous a ∧ Continuous e ∧ a s = c ∧ (∀ t, |e t| ≤ δ) ∧
      ∀ t ∈ Icc s H, HasDerivAt a (drift (a t) + (r t + e t)) t := by
  let η := δ/4
  have h : 0 < η := by unfold η; positivity
  have cf : Continuous (regularized η) := by unfold regularized root; fun_prop
  obtain ⟨a,ca,start,da⟩ := damped_solution st (by positivity) cf cr c (gain h)
  let e t := regularized η (a t) - drift (a t)
  refine ⟨a,e,ca,by unfold e regularized root drift; fun_prop,start,?_,?_⟩
  · intro t
    obtain ⟨l₁,u₁⟩ := abs_le.mp (root_near h (a t))
    obtain ⟨l₂,u₂⟩ := abs_le.mp (root_near h (-a t))
    unfold e regularized drift
    apply abs_le.mpr
    constructor <;> linarith [show η = δ/4 from rfl]
  intro t ht
  apply (da t ht).congr_deriv
  unfold e; ring

end
end APulso.Feedback
