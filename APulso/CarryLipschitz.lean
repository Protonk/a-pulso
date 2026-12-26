import APulso.RowSilence

/-! A uniform bound on a background profile controls all normalized
rows. Take differences at a common kick to estimate the measured test.
Only the rows themselves need to be continuous. -/

namespace APulso.Feedback
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Nine Set
noncomputable section

variable {u v : ℝ → State} {a b : ℝ → ℝ} {z : ℤ → ℝ → ℂ} {ε s H B t : ℝ}

private theorem row_cap (hz : RowSystem z a ε s H)
    (bound : ∀ x ∈ Icc s H, |a x| ≤ B)
    {M : ℝ} (cap : ∀ m, ∀ x ∈ Icc s H, ‖z m x‖ ≤ M)
    (i : ℤ) (ht : t ∈ Icc s H) : ‖z i t‖ ≤ (B/4 + |ε| * M) * (t-s) := by
  let r := length (key i)^2
  let p (x : ℝ) := Real.exp (r * (x-t))
  let e (x : ℝ) := input a s x • direction i + feed z ε s i x
  have cp : Continuous p := by unfold p; fun_prop
  have cz : ContinuousOn (fun x => p x • z i x) (Icc s t) :=
    cp.continuousOn.smul ((hz.cont i).mono (Icc_subset_Icc_right ht.2))
  have law (x : ℝ) (hx : x ∈ Ico s t) :
      HasDerivWithinAt (fun y => p y • z i y) (p x • e x) (Ici x) x := by
    have dp : HasDerivAt p (p x * r) x := by
      simpa [p] using ((((hasDerivAt_id' x).sub_const t).const_mul r).exp)
    apply (dp.hasDerivWithinAt.smul (hz.law i x ⟨hx.1,hx.2.trans_le ht.2⟩)).congr_deriv
    unfold e r
    rw [smul_add, smul_add, smul_add, ← mul_smul, mul_neg, neg_smul]
    abel
  have force (x : ℝ) (hx : x ∈ Ico s t) : ‖p x • e x‖ ≤ B/4 + |ε| * M := by
    have hx' : x ∈ Icc s H := ⟨hx.1,hx.2.le.trans ht.2⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < p x from Real.exp_pos _)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hx.2.le)))).trans
    apply (norm_add_le _ _).trans
    apply add_le_add _ (feed_bound M cap i x hx')
    rw [norm_smul]
    have size : ‖direction i‖ ≤ 1 := by unfold direction; split <;> simp
    apply (mul_le_of_le_one_right (norm_nonneg _) size).trans
    rw [Real.norm_eq_abs, input, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith [hx.1]))).trans (bound x hx')) (by norm_num)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment cz law force t (right_mem_Icc.mpr ht.1)
  simpa [hz.init, p] using h

/-- Uniform control of normalized rows, including all repeated transfers. -/
theorem row_bound (hz : RowSystem z a ε s H) (small : |ε| * (H-s) ≤ 1/2)
    (bound : ∀ x ∈ Icc s H, |a x| ≤ B) (i : ℤ) (ht : t ∈ Icc s H) :
    ‖z i t‖ ≤ (H-s) * B / 2 := by
  let S := {y : ℝ | ∃ m, ∃ x ∈ Icc s H, ‖z m x‖ = y}
  have ne : S.Nonempty := ⟨_,i,t,ht,rfl⟩
  let M := sSup S
  have cap (m) (x) (hx : x ∈ Icc s H) : ‖z m x‖ ≤ M := by
    apply le_csSup _ (show ‖z m x‖ ∈ S from ⟨m,x,hx,rfl⟩)
    obtain ⟨C,hC⟩ := hz.bounded
    refine ⟨C,?_⟩
    rintro _ ⟨j,y,hy,rfl⟩
    exact hC j y hy
  have m0 := (norm_nonneg _).trans (cap i t ht)
  have b0 := (abs_nonneg _).trans (bound t ht)
  have total : M ≤ (B/4 + |ε| * M) * (H-s) := by
    apply csSup_le ne
    rintro _ ⟨j,y,hy,rfl⟩
    exact (row_cap hz bound cap j hy).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 s) (by positivity))
  apply (cap i t ht).trans
  linarith only [total, mul_le_mul_of_nonneg_right small m0]

/-- At a common kick, compare the scalar tests through the difference
of their background profiles. -/
theorem test_lipschitz (hu : RowSystem (change u a ε) a ε s H)
    (hv : RowSystem (change v b ε) b ε s H) (ne : ε ≠ 0)
    (small : |ε| * (H-s) ≤ 1/2) (bound : ∀ x ∈ Icc s H, |a x - b x| ≤ B)
    (ht : t ∈ Icc s H) : |test (u t) - test (v t)| ≤ |ε| * (H-s) * B := by
  have short : |ε| * (t-s) < 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) (abs_nonneg ε)).trans_lt
      (small.trans_lt (by norm_num))
  have diff : ∀ x ∈ Icc s H, |mix 1 (-1) a b x| ≤ B := by
    simpa [mix,sub_eq_add_neg] using bound
  have d := row_bound (hu.combine hv 1 (-1)) small diff 1 ht
  simp only [one_smul,neg_smul,← sub_eq_add_neg,change,x_row,if_neg (by decide : (1:ℤ) ≠ 0),
    sub_zero,(driven_rows (hu.restrict ht.2) ne ht.1 short).1,
    (driven_rows (hv.restrict ht.2) ne ht.1 short).1] at d
  rw [← sub_div,← mul_sub,← Complex.ofReal_sub,norm_div,norm_mul,norm_neg,Complex.norm_I,
    one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    div_le_iff₀ (abs_pos.mpr ne)] at d
  have b0 := (abs_nonneg _).trans (bound t ht)
  have sh := sub_nonneg.mpr (ht.1.trans ht.2)
  exact d.trans (by linarith only [show 0 ≤ |ε| * (H-s) * B by positivity])

end
end APulso.Feedback
