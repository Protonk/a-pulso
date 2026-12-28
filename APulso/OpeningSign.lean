import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace APulso.Crosswind
open Set Filter
open scoped Topology

/-- Compare with a quadratic barrier. The rate needs a right derivative only
at launch and need not be continuous on any positive interval. -/
theorem opening_sign {f g : ℝ → ℝ} {c : ℝ} (cf : ContinuousOn f (Ici 0))
    (df : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici t) t)
    (hf : f 0 = 0) (hg : g 0 = 0) (dg : HasDerivWithinAt g c (Ici 0) 0) (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < c * f t := by
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    ((dg.mono Ioi_subset_Ici_self).const_mul c)
  obtain ⟨δ,hδ,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (lim.eventually (lt_mem_nhds (show c*c/2 < c*c by nlinarith [sq_pos_of_ne_zero hc])))
  have bound (x : ℝ) (hx : x ∈ Ico 0 δ) : -(c*g x) ≤ -(c*c/4)*1*x + -(c*c/4)*x*1 := by
    rcases hx.1.eq_or_lt with e|pos
    · rw [← e,hg]; simp
    have h : c*c/2 < slope (fun t => c*g t) 0 x := good ⟨pos,hx.2⟩
    rw [slope_def_field,hg,mul_zero,sub_zero,sub_zero,lt_div_iff₀ pos] at h
    linarith
  have cmp := image_le_of_deriv_right_le_deriv_boundary
    ((cf.const_mul c).neg.mono Icc_subset_Ici_self)
    (fun x hx => ((df x hx.1).const_mul c).neg)
    (B := fun x => (-(c*c/4)*x)*x) (by simp [hf]) (by fun_prop)
    (fun x _ => (((hasDerivAt_id' x).const_mul (-(c*c/4))).mul
      (hasDerivAt_id' x)).hasDerivWithinAt) bound
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have h := cmp ⟨ht.1.le,ht.2.le⟩
  have pos := mul_pos (div_pos (mul_self_pos.mpr hc) (by norm_num : (0:ℝ) < 4))
    (mul_self_pos.mpr ht.1.ne')
  change -(c * f t) ≤ -(c*c/4)*t*t at h
  linarith

end APulso.Crosswind
