import APulso.RealRates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A nontrivial finite chain of real rates cannot vanish faster
than every power at the switch. Compare with a monomial by Cauchy's
mean value theorem, requiring no derivative at the switch itself. -/

namespace APulso.RealRates
open Set Filter
open scoped Topology

variable {H : ℝ} {f g : ℝ → ℝ}

private theorem power_of_deriv (cf : ContinuousOn f (Ici H)) (start : f H = 0)
    (df : ∀ t, H < t → HasDerivAt f (g t) t) (m : ℕ) {c : ℝ}
    (bound : ∀ᶠ t in 𝓝[>] H, c * (t-H)^m ≤ |g t|) :
    ∀ᶠ t in 𝓝[>] H, c / (m+1:ℝ) * (t-H)^(m+1) ≤ |f t| := by
  obtain ⟨b,hb,lower⟩ := (nhdsGT_basis H).eventually_iff.mp bound
  apply (nhdsGT_basis H).eventually_iff.mpr
  refine ⟨b,hb,fun t ht => ?_⟩
  have dp (u : ℝ) : HasDerivAt (fun x => (x-H)^(m+1)) ((m+1:ℝ)*(u-H)^m) u := by
    simpa using ((hasDerivAt_id' u).sub_const H).fun_pow (m+1)
  obtain ⟨u,hu,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g ht.1
    (cf.mono Icc_subset_Ici_self) (fun x hx => df x hx.1) _ _ (by fun_prop)
    (fun x _ => dp x)
  have tu := pow_pos (sub_pos.mpr hu.1) m
  have tt := pow_pos (sub_pos.mpr ht.1) (m+1)
  have slope := congrArg (fun x : ℝ => |x|) eq
  simp only [start, sub_self, zero_pow (Nat.succ_ne_zero m), sub_zero, abs_mul,
    abs_of_pos tt, abs_of_pos tu, abs_of_pos (by positivity : 0 < (m+1:ℝ))] at slope
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < m+1)]
  apply le_of_mul_le_mul_right _ tu
  linarith only [slope, mul_le_mul_of_nonneg_left (lower (show u ∈ Ioo H b from ⟨hu.1,hu.2.trans ht.2⟩)) tt.le]

private theorem exp_lower (H r : ℝ) :
    ∀ᶠ t in 𝓝[>] H, Real.exp (r*H) / 2 < Real.exp (r*t) := by
  have c : Continuous (fun t => Real.exp (r*t)) := by fun_prop
  exact (c.continuousWithinAt (x := H)).tendsto.eventually_const_lt (by
    linarith [Real.exp_pos (r*H)])

private theorem weight_lower {m : ℕ} {c : ℝ} (r : ℝ)
    (bound : ∀ᶠ t in 𝓝[>] H, c * (t-H)^m ≤ |f t|) :
    ∀ᶠ t in 𝓝[>] H, Real.exp (r*H) / 2 * c * (t-H)^m ≤ |Real.exp (r*t) * f t| := by
  filter_upwards [bound,exp_lower H r] with t h he
  rw [mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (mul_le_mul_of_nonneg_right he.le (abs_nonneg _))

/-- Near the right of the switch, every nonzero real-rate trace admits
a lower bound by some fixed positive multiple of a power of the delay. -/
theorem lower_power {H : ℝ} {rs : List ℝ} {f : ℝ → ℝ}
    (hf : RealRates H rs f) (nz : ¬ EqOn f 0 (Ici H)) :
    ∃ (m : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ t in 𝓝[>] H, c * (t-H)^m ≤ |f t| := by
  induction rs generalizing f with
  | nil => exact (nz hf).elim
  | cons r rs ih =>
    obtain ⟨cf,u,hu,df⟩ := hf
    by_cases start : f H = 0
    · let w t := Real.exp (-r*t) * f t
      let v t := Real.exp (-r*t) * u t
      have cw : ContinuousOn w (Ici H) := ContinuousOn.mul (by fun_prop) cf
      have zero : w H = 0 := by simp [w,start]
      have dw (t : ℝ) (ht : H < t) : HasDerivAt w (v t) t := by
        apply ((((hasDerivAt_id' t).const_mul (-r)).exp).mul (df t ht)).congr_deriv
        unfold v
        ring
      have unz : ¬ EqOn u 0 (Ici H) := by
        intro eq
        apply nz
        intro x hx
        have flat (t : ℝ) (ht : t ∈ Ioo H x) : HasDerivAt w 0 t := by
          simpa [v,eq ht.1.le] using dw t ht.1
        have sol := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (show H ≤ x from hx) (cw.mono Icc_subset_Ici_self) (f' := fun _ => 0)
          flat intervalIntegrable_const
        rw [zero,sub_zero] at sol
        simpa [w,Real.exp_ne_zero] using sol.symm
      obtain ⟨m,c,hc,low⟩ := ih hu unz
      have out := power_of_deriv cw zero dw m (weight_lower (-r) low)
      refine ⟨m+1, Real.exp (r*H) / 2 * (Real.exp (-r*H) / 2 * c / (m+1:ℝ)),
        by positivity,?_⟩
      filter_upwards [weight_lower r out] with t ht
      simpa [w,← mul_assoc,← Real.exp_add] using ht
    · have pos := abs_pos.mpr start
      refine ⟨0,|f H| / 2,half_pos pos,?_⟩
      have lim := ((cf H self_mem_Ici).abs.mono Ioi_subset_Ici_self).tendsto
      filter_upwards [lim.eventually_const_lt (half_lt_self pos)] with t ht
      simpa using ht.le

end APulso.RealRates
