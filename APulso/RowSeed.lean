import APulso.ReturnProfile
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A compactly supported smooth excursion whose successive derivatives
preserve the direct return and have zero impulse. -/

namespace APulso.Nine
open Filter Real DrivenRows
open scoped Topology ContDiff
noncomputable section

structure ClosedDrive (a : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  before : ∀ t ≤ 1/2, a t = 0 ∧ (deriv a + a) t = 0
  at_rest : ∀ t, 7/8 < t → a t = 0 ∧ (deriv a + a) t = 0
  impulse : (∫ t in (1/2:ℝ)..1, (deriv a + a) t) = 0
  heat_off : ∀ t, 7/8 < t → response 2 (1/2) t (input a (1/2)) = 0

theorem ClosedDrive.after {a : ℝ → ℝ} (h : ClosedDrive a) (t : ℝ) (ht : 1 ≤ t) :
    a t = 0 ∧ (deriv a + a) t = 0 := h.at_rest t (by linarith)

theorem ClosedDrive.direct {a : ℝ → ℝ} (h : ClosedDrive a) :
    response 2 (1/2) 1 (input a (1/2)) = 0 := h.heat_off 1 (by norm_num)

private structure Interior (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  off : ∀ t, t ≤ 1/2 ∨ 7/8 < t → g =ᶠ[𝓝 t] fun _ => 0

private def shape (g : ℝ → ℝ) (t : ℝ) := 4 * (deriv g t + g t)

variable {g : ℝ → ℝ}

private theorem Interior.diff (h : Interior g) : Interior (deriv g) := by
  refine ⟨ContDiff.deriv' (by simpa using h.smooth), fun t ht => ?_⟩
  simpa using (h.off t ht).deriv

private theorem Interior.shaped (h : Interior g) : Interior (shape g) := by
  refine ⟨contDiff_const.mul (h.diff.smooth.add h.smooth), fun t ht => ?_⟩
  filter_upwards [h.off t ht, h.diff.off t ht] with x hx dx
  simp [shape, show g x = 0 from hx, show deriv g x = 0 from dx]

private theorem Interior.zero (h : Interior g) (t : ℝ) (ht : t ≤ 1/2 ∨ 7/8 < t) :
    g t = 0 ∧ (deriv g + g) t = 0 := by
  have hg : g t = 0 := (h.off t ht).eq_of_nhds
  have dg : deriv g t = 0 := (h.diff.off t ht).eq_of_nhds
  simp [hg,dg]

private theorem Interior.response_eq (h : Interior g) (t : ℝ) :
    response 2 (1/2) t (input (shape g) (1/2)) = exp (-(t-1/2)) * g t :=
  direct_shape h.shaped.smooth.continuous
    (fun x => (h.smooth.differentiable (by simp) x).hasDerivAt)
    (fun _ => rfl) (h.zero _ (.inl le_rfl)).1 t

private theorem Interior.comm (h : Interior g) : deriv (shape g) = shape (deriv g) := by
  funext t
  exact ((((h.diff.smooth.differentiable (by simp) t).hasDerivAt).add
    (h.smooth.differentiable (by simp) t).hasDerivAt).const_mul 4).deriv

private theorem Interior.integral (h : Interior g) :
    (∫ t in (1/2:ℝ)..1, deriv g t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (h.smooth.differentiable (by simp) t).hasDerivAt)
    (h.diff.smooth.continuous.intervalIntegrable _ _),
    (h.zero 1 (.inr (by norm_num))).1, (h.zero _ (.inl le_rfl)).1, sub_zero]

private theorem Interior.closed (h : Interior g) : ClosedDrive (deriv (shape g)) := by
  refine ⟨h.shaped.diff.smooth, fun t ht => h.shaped.diff.zero t (.inl ht),
    fun t ht => h.shaped.diff.zero t (.inr ht), ?_, ?_⟩
  · simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add
      (h.shaped.diff.diff.smooth.continuous.intervalIntegrable _ _)
      (h.shaped.diff.smooth.continuous.intervalIntegrable _ _),
      h.shaped.diff.integral, h.shaped.integral, add_zero]
  · intro t ht
    rw [h.comm, h.diff.response_eq, (h.diff.zero t (.inr ht)).1, mul_zero]

theorem row_seed : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ t ≤ 1/2, a t = 0) ∧ a 1 = 0 ∧
    response 2 (1/2) 1 (input a (1/2)) = 0 ∧
    (∀ t, 0 ≤ response 2 (1/2) t (input a (1/2))) ∧
    0 < response 2 (1/2) (3/4) (input a (1/2)) ∧ ClosedDrive (deriv a) ∧
    ClosedDrive (deriv (deriv a)) ∧ ClosedDrive (deriv (deriv (deriv a))) := by
  let φ (t : ℝ) := expNegInvGlue ((t-5/8)*(7/8-t))
  have h : Interior φ := by
    refine ⟨expNegInvGlue.contDiff.comp (by fun_prop), fun t ht => ?_⟩
    rcases ht with ht|ht
    · filter_upwards [gt_mem_nhds (show t < 5/8 by linarith)] with x hx
      exact expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) (by linarith))
    · filter_upwards [lt_mem_nhds ht] with x hx
      exact expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (by linarith) (by linarith))
  refine ⟨shape φ, h.shaped.smooth, fun t ht => (h.shaped.zero t (.inl ht)).1,
    (h.shaped.zero 1 (.inr (by norm_num))).1, ?_, ?_, ?_, h.closed, ?_, ?_⟩
  · rw [h.response_eq, (h.zero 1 (.inr (by norm_num))).1, mul_zero]
  · intro t
    rw [h.response_eq]
    exact mul_nonneg (exp_pos _).le (expNegInvGlue.nonneg _)
  · rw [h.response_eq]
    exact mul_pos (exp_pos _) (expNegInvGlue.pos_of_pos (by norm_num))
  · rw [h.comm]
    exact h.diff.closed
  · rw [h.comm, h.diff.comm]
    exact h.diff.diff.closed

end
end APulso.Nine
