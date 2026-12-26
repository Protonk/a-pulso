import APulso.EraseBump
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Positivity survives descent after integrating against a decreasing
exponential. No sign condition on the descended functions is needed. -/

namespace APulso.Erase
open Set Real Filter Topology MeasureTheory Finset
noncomputable section

variable {s : ℝ} {x : Jet} {u : Stack} {f : ℕ → Jet} {b : ℕ → ℕ → ℝ}

theorem Pulse.cont (h : Pulse x s) (n : ℕ) : Continuous (x n) :=
  continuous_iff_continuousAt.mpr fun t => (h.der n t).continuousAt

def moment (s r : ℝ) (g : ℝ → ℝ) := ∫ t in s..s+1, exp (-r*t)*g t

theorem Pulse.parts (h : Pulse x s) (r : ℝ) :
    moment s r (x 1) = r * moment s r (x 0) := by
  have d (t : ℝ) : HasDerivAt (fun y => exp (-r*y)) (-r * exp (-r*t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-r)).exp
  unfold moment
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => d t)
    (fun t _ => h.der 0 t) ((show Continuous fun t => -r * exp (-r*t) by fun_prop).intervalIntegrable _ _)
    ((h.cont 1).intervalIntegrable _ _),h.off 0 s (by simp),h.off 0 (s+1) (by simp)]
  simp only [mul_assoc,intervalIntegral.integral_const_mul]
  ring

theorem Series.lower (h : Series s f b) (r : ℝ) (pos : ∀ i, 0 ≤ moment s r (f i 0)) :
    moment s r (f 0 0) ≤ moment s r (total f 0) := by
  let g (i : ℕ) (t : ℝ) := exp (-r*t)* f i 0 t
  have cg (i : ℕ) : Continuous (g i) := (by fun_prop : Continuous (fun t => exp (-r*t))).mul
    ((h.pulse i).cont _)
  have lim : Tendsto (fun N => ∫ t in s..s+1, ∑ i ∈ range N, g i t) atTop
      (𝓝 (moment s r (total f 0))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => exp (-r*t) * ∑' i, b 0 i)
    · exact Eventually.of_forall fun N =>
        (continuous_finsetSum _ (fun i _ => cg i)).aestronglyMeasurable
    · refine Eventually.of_forall fun N => ae_of_all _ fun t _ => ?_
      apply (norm_sum_le _ _).trans
      simp only [g,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _),← mul_sum]
      gcongr
      exact (sum_le_sum (fun i _ => h.cap i 0 t)).trans
        ((h.sum _).sum_le_tsum _ (fun i _ => (abs_nonneg _).trans (h.cap i 0 t)))
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · refine ae_of_all _ fun t _ => ?_
      simpa only [g,total,mul_sum] using
        (tendsto_const_nhds (x := exp (-r*t))).mul (h.at_time 0 t).hasSum.tendsto_sum_nat
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [intervalIntegral.integral_finsetSum (fun i _ => (cg i).intervalIntegrable _ _)]
  exact single_le_sum (f := fun i => moment s r (f i 0)) (fun i _ => pos i)
    (mem_range.mpr (by omega : 0 < N))

def Positive (s : ℝ) (u : Stack) : Prop :=
  ∀ m r, 0 ≤ r → 0 ≤ moment s r (u m 0)

theorem Positive.link (p : Positive s u) (h : ∀ i, Pulse (u i) s)
    (m : ℕ) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ moment s r (Erase.link u m 0) := by
  have eq : moment s r (Erase.link u m 0) =
      alpha m * moment s r (u (m+1) 1) + kappa m * moment s (r+2) (u (m+2) 0) := by
    unfold moment
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro t _
      simp only [Erase.link,damp,show -(r+2)*t = -r*t + -2*t by ring,exp_add]
      ring
    all_goals
      have := (h (m+1)).cont 1
      have := (h (m+2)).cont 0
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [eq,(h (m+1)).parts]
  exact add_nonneg (mul_nonneg (by unfold alpha; positivity) (mul_nonneg hr (p _ _ hr)))
    (mul_nonneg (by unfold kappa; positivity) (p _ _ (by linarith)))


theorem Seed.lower (h : Seed x s) (p : ∀ t, 0 ≤ x 0 t) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    moment s r (x 0) ≤ moment s r (solution x m 0) := by
  have ok (i : ℕ) : Positive s (iterate x i) := by
    induction i with
    | zero =>
      intro j a _
      exact intervalIntegral.integral_nonneg (by linarith : s ≤ s+1)
        (fun t _ => mul_nonneg (exp_pos _).le (p t))
    | succ i ih =>
      intro j a ha
      have hp (k : ℕ) := ih.link (h.control i).pulse (j+k) a ha
      exact (hp 0).trans (((h.control i).links h.start (by positivity) j).lower a hp)
  exact (h.series m).lower r fun i => ok i m r hr

def mass (r : ℝ) := moment 0 r bump

theorem mass_pos (r : ℝ) : 0 < mass r := by
  have c : Continuous bump := by
    rw [show bump = seed 0 0 from funext (fun x => by simp [seed])]
    exact (valid le_rfl).toPulse.cont 0
  apply intervalIntegral.integral_pos (by norm_num : (0:ℝ) < 0+1)
    (Continuous.continuousOn (by fun_prop))
  · exact fun t _ => mul_nonneg (exp_pos _).le (bump_nonneg _)
  exact ⟨1/2,by norm_num,mul_pos (exp_pos _) (bump_pos (by norm_num))⟩

abbrev U (s : ℝ) := solution (seed s)

theorem lower (hs : 0 ≤ s) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    exp (-r*s) * mass r ≤ moment s r (U s m 0) := by
  have pos (t : ℝ) : 0 ≤ seed s 0 t := by simpa [seed] using bump_nonneg (t-s)
  apply le_trans _ ((valid hs).lower pos m hr)
  unfold mass moment
  have e := intervalIntegral.integral_comp_sub_right (a := s) (b := s+1)
    (fun t => exp (-r*t)*bump t) s
  rw [sub_self,show s+1-s = 0+1 by ring] at e
  rw [← e,← intervalIntegral.integral_const_mul]
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← mul_assoc,← exp_add,show -r*s + -r*(t-s) = -r*t by ring]
  simp [seed]

def bound (n : ℕ) := 2 * W 0 n

theorem bound_pos (n : ℕ) : 0 < bound n := mul_pos (by norm_num) (W_pos _ _)

theorem uniform (hs : 0 ≤ s) (m n : ℕ) (t : ℝ) : |U s m n t| ≤ bound n :=
  ((valid hs).solved.cap m n t).trans (mul_le_mul_of_nonneg_left
    ((antitone_nat_of_succ_le (f := fun m => W m n) (fun k => W_mono k n)) (Nat.zero_le m)) (by norm_num))

theorem upper (hs : 0 ≤ s) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    moment s r (U s m 0) ≤ exp (-r*s) * bound 0 := by
  apply (le_abs_self _).trans
  have h : ∀ t ∈ uIoc s (s+1), ‖exp (-r*t)*U s m 0 t‖ ≤ exp (-r*s) * bound 0 := by
    intro t ht
    rw [uIoc_of_le (by linarith : s ≤ s+1)] at ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1.le (by linarith)))
      (uniform hs _ _ _) (by positivity) (by positivity)
  simpa [moment] using intervalIntegral.norm_integral_le_of_norm_le_const h

end
end APulso.Erase
