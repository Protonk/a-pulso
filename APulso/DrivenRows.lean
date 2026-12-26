import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A scalar observation of a driven family of damped rows. A bound
on the whole family controls errors which feed back into a chosen row.
No truncation or differentiation of a supremum is required. -/

namespace APulso.DrivenRows
open Real Set MeasureTheory
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {s t r : ℝ}

/-- Heat response of a single real source at one damping rate. -/
def response (r s t : ℝ) (b : ℝ → ℝ) : ℝ :=
  ∫ x in s..t, exp (r * (x-t)) * b x

/-- With zero initial data the response to b in direction c is
exact up to the integrated norm of the remainder. -/
theorem row_error {z e : ℝ → E} {b : ℝ → ℝ} {c : E} {C : ℝ}
    (st : s ≤ t) (hr : 0 ≤ r) (cz : ContinuousOn z (Icc s t))
    (cb : ContinuousOn b (Icc s t)) (ce : ContinuousOn e (Icc s t))
    (init : z s = 0)
    (law : ∀ x ∈ Ico s t, HasDerivWithinAt z
      ((-r) • z x + b x • c + e x) (Ici x) x)
    (bound : ∀ x ∈ Icc s t, ‖e x‖ ≤ C) :
    ‖z t - response r s t b • c‖ ≤ C * (t-s) := by
  let p x := exp (r * (x-t))
  have cp : Continuous p := by unfold p; fun_prop
  have dp (x : ℝ) : HasDerivAt p (p x * r) x := by
    simpa [p] using ((((hasDerivAt_id' x).sub_const t).const_mul r).exp)
  have der (x : ℝ) (hx : x ∈ Ioo s t) :
      HasDerivWithinAt (fun y => p y • z y)
        ((p x * b x) • c + p x • e x) (Ioi x) x := by
    have d := (dp x).hasDerivWithinAt.smul
      ((law x ⟨hx.1.le,hx.2⟩).mono Ioi_subset_Ici_self)
    convert! d using 1
    rw [smul_add, smul_add, ← mul_smul, ← mul_smul, mul_neg, neg_smul]
    abel
  have c₁ : ContinuousOn (fun x => (p x * b x) • c) (Icc s t) := (cp.continuousOn.mul cb).smul (continuousOn_const (c := c))
  have c₂ : ContinuousOn (fun x => p x • e x) (Icc s t) := cp.continuousOn.smul ce
  have sol := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le st
    (cp.continuousOn.smul cz) der ((c₁.add c₂).intervalIntegrable_of_Icc st)
  change (∫ x in s..t, (p x * b x) • c + p x • e x) = p t • z t - p s • z s at sol
  simp only [init, smul_zero, sub_zero,
    show p t = 1 by simp [p], one_smul] at sol
  rw [intervalIntegral.integral_add (c₁.intervalIntegrable_of_Icc st)
      (c₂.intervalIntegrable_of_Icc st), intervalIntegral.integral_smul_const] at sol
  rw [← sol, show response r s t b = ∫ x in s..t, p x * b x from rfl, add_sub_cancel_left,
    ← abs_of_nonneg (sub_nonneg.mpr st)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le st]
  intro x hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < p x from exp_pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hx.2)))).trans (bound x ⟨hx.1.le,hx.2⟩)

theorem response_bounds {b : ℝ → ℝ} (st : s ≤ t) (hr : 0 ≤ r)
    (cb : ContinuousOn b (Icc s t)) (pos : ∀ x ∈ Icc s t, 0 ≤ b x) :
    exp (r * (s-t)) * (∫ x in s..t, b x) ≤ response r s t b ∧
      response r s t b ≤ ∫ x in s..t, b x := by
  have cp : ContinuousOn (fun x => exp (r * (x-t)) * b x) (Icc s t) :=
    ContinuousOn.mul (by fun_prop) cb
  unfold response
  rw [← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on st
      ((cb.const_mul _).intervalIntegrable_of_Icc st) (cp.intervalIntegrable_of_Icc st)
    intro x hx
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 _) hr)) (pos x hx)
  · apply intervalIntegral.integral_mono_on st (cp.intervalIntegrable_of_Icc st)
      (cb.intervalIntegrable_of_Icc st)
    exact fun x hx => mul_le_of_le_one_left (pos x hx)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hx.2)))

/-- For a bounded family with common signed input b and feedback
rate K, the deviation from the direct response is bounded by the
integrated absolute input times γ/(1−γ), where γ = K(t−s). -/
theorem feedback_error {z e : ι → ℝ → E} {b : ℝ → ℝ} {c : ι → E} {rate : ι → ℝ} {K : ℝ}
    (st : s ≤ t) (hK : 0 ≤ K) (small : K * (t-s) < 1)
    (cb : ContinuousOn b (Icc s t))
    (hr : ∀ i, 0 ≤ rate i) (size : ∀ i, ‖c i‖ ≤ 1)
    (cz : ∀ i, ContinuousOn (z i) (Icc s t)) (ce : ∀ i, ContinuousOn (e i) (Icc s t))
    (bounded : ∃ B : ℝ, ∀ i, ∀ x ∈ Icc s t, ‖z i x‖ ≤ B)
    (init : ∀ i, z i s = 0)
    (law : ∀ i, ∀ x ∈ Ico s t, HasDerivWithinAt (z i)
      ((-rate i) • z i x + b x • c i + e i x) (Ici x) x)
    (feedback : ∀ M : ℝ, (∀ i, ∀ x ∈ Icc s t, ‖z i x‖ ≤ M) →
      ∀ i, ∀ x ∈ Icc s t, ‖e i x‖ ≤ K * M)
    (j : ι) :
    ‖z j t - response (rate j) s t b • c j‖ ≤
      K * (t-s) * ((∫ x in s..t, |b x|) / (1 - K * (t-s))) := by
  let S := {y : ℝ | ∃ i, ∃ x ∈ Icc s t, ‖z i x‖ = y}
  have ne : S.Nonempty := ⟨_,j,s,left_mem_Icc.mpr st,rfl⟩
  let M := sSup S
  have cap (i) (x) (hx : x ∈ Icc s t) : ‖z i x‖ ≤ M := by
    apply le_csSup _ (show ‖z i x‖ ∈ S from ⟨i,x,hx,rfl⟩)
    obtain ⟨B,hB⟩ := bounded
    refine ⟨B,?_⟩
    rintro _ ⟨k,y,hy,rfl⟩
    exact hB k y hy
  have m0 := (norm_nonneg _).trans (cap j s (left_mem_Icc.mpr st))
  let γ := K * (t-s)
  have g0 : 0 ≤ γ := mul_nonneg hK (sub_nonneg.mpr st)
  have err (i) (x) (hx : x ∈ Icc s t) :
      ‖z i x - response (rate i) s x b • c i‖ ≤ γ * M := by
    have sub : Icc s x ⊆ Icc s t := Icc_subset_Icc_right hx.2
    have h := row_error hx.1 (hr i) ((cz i).mono sub) (cb.mono sub) ((ce i).mono sub)
      (init i) (fun y hy => law i y ⟨hy.1,hy.2.trans_le hx.2⟩)
      (fun y hy => feedback M cap i y (sub hy))
    exact h.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 s)
      (mul_nonneg hK m0)).trans_eq (by unfold γ; ring))

  have total : M ≤ γ*M + (∫ x in s..t, |b x|) := by
    apply csSup_le ne
    rintro _ ⟨i,x,hx,rfl⟩
    have sub : Icc s x ⊆ Icc s t := Icc_subset_Icc_right hx.2
    have damped : ‖response (rate i) s x b‖ ≤ ∫ y in s..x, |b y| := by
      apply le_trans _ (response_bounds hx.1 (hr i) (cb.abs.mono sub) (fun _ _ => abs_nonneg _)).2
      unfold response
      apply (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
      exact le_of_eq (intervalIntegral.integral_congr (fun y _ => by
        simp [Real.norm_eq_abs, abs_of_pos (exp_pos _)]))
    apply (norm_le_norm_sub_add (z i x) (response (rate i) s x b • c i)).trans
    apply add_le_add (err i x hx)
    rw [norm_smul]
    apply ((mul_le_of_le_one_right (norm_nonneg _) (size i)).trans damped).trans
    apply intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 _ (cb.abs.intervalIntegrable_of_Icc st)
    exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
  apply (err j t (right_mem_Icc.mpr st)).trans
  apply mul_le_mul_of_nonneg_left _ g0
  rw [le_div_iff₀ (sub_pos.mpr small)]
  change M * (1-γ) ≤ _
  linarith only [total]

end
end APulso.DrivenRows
