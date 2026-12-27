import APulso.ThreadProfile
import APulso.CoastReplay

/-! Vary the prehistory of the blue thread. A pulse in the original
velocity can move a label without changing the subsequent drive. -/

namespace APulso.Thread
open Nine Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Real Set

/-- A signed drive can realize any change of the push height coefficient
while keeping the same transverse replay through its entire horizon. -/
theorem shift_prefix {b b' : ℝ → ℝ} {T : ℝ} {v : ℝ → State}
    (db : ∀ t, HasDerivAt b (b' t) t) (cb : Continuous b')
    (hv : Transverse b (b'+b) (1/2) T 4 v) (L : ℝ) :
    ∃ c c' : ℝ → ℝ, (∀ t, HasDerivAt c (c' t) t) ∧ Continuous c' ∧
      c 0 = b 0 ∧ c' 0 = b' 0 ∧
      (∀ t, 1/2 ≤ t → c t = b t ∧ c' t = b' t ∧ (c'+c) t = (b'+b) t) ∧
      (∫ t in (0:ℝ)..1/2, c t) = (∫ t in (0:ℝ)..1/2, b t) + L ∧
      Transverse c (c'+c) (1/2) T 4 v := by
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun t => (P_deriv t).continuousAt
  let pulse := fun t : ℝ => P (2*t)
  have cont : Continuous pulse := cp.comp (by fun_prop : Continuous (fun t : ℝ => 2*t))
  let mass := ∫ t in (0:ℝ)..1/2, pulse t
  have neg : 0 < ∫ t in (0:ℝ)..1/2, -pulse t := by
    apply intervalIntegral.integral_pos (by norm_num) cont.neg.continuousOn
    · intro x hx
      rw [Pi.neg_apply]
      unfold pulse P
      rw [indicator_of_mem (show 2*x ∈ Icc (0:ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
      simp only [neg_mul, neg_neg]
      positivity
    · refine ⟨1/4, by norm_num, ?_⟩
      rw [Pi.neg_apply]
      unfold pulse
      rw [show (2:ℝ)*(1/4) = 1/2 by norm_num, P_half]
      norm_num
  rw [intervalIntegral.integral_neg] at neg
  have nz : mass ≠ 0 := (neg_pos.mp neg).ne
  let k := L / mass
  let c := fun t => b t + k * pulse t
  let c' := fun t => b' t + k * (2 * a (2*t))
  have same (t : ℝ) (ht : 1/2 ≤ t) :
      c t = b t ∧ c' t = b' t ∧ (c'+c) t = (b'+b) t := by
    obtain ⟨hp,ha,_⟩ := after (show 1 ≤ 2*t by linarith)
    simp [c,c',pulse,hp,ha]
  refine ⟨c,c',?_,?_,?_,?_,same,?_,?_,?_⟩
  · intro t
    have d := (P_deriv (2*t)).comp t ((hasDerivAt_id' t).const_mul 2)
    simpa [c,c',pulse,Function.comp_def,mul_comm,Pi.add_def] using (db t).add (d.const_mul k)
  · unfold c'
    exact cb.add (continuous_const.mul (continuous_const.mul (a_cont.comp (by fun_prop))))
  · simp [c,pulse,P_zero]
  · simp [c',a_zero]
  · have bc : Continuous b := continuous_iff_continuousAt.mpr fun t => (db t).continuousAt
    unfold c
    rw [intervalIntegral.integral_add (bc.intervalIntegrable _ _)
      ((cont.const_mul k).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    exact congrArg (_ + ·) (div_mul_cancel₀ L nz)
  · apply hv.path.changeForce
    intro t ht
    simp only [ux,(same t ht.1).2.2]
  · simpa only [ux,(same (1/2) le_rfl).1] using hv.jump

end APulso.Thread
