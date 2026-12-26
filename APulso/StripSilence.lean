import APulso.Strips

/-! An empty longitudinal strip remains empty. A single exponential
majorant handles the whole strip for any finite horizon and any wind
strength. -/

namespace APulso.Slice.Strip
open Set Filter
noncomputable section

variable {ι : Type} [Fintype ι] {z : ℤ → ℝ → ℂ} {q : ι → ℕ} {K b H : ℝ}

private def source (z : ℤ → ℝ → ℂ) (q : ι → ℕ) (K b : ℝ) (j : ℤ) (t : ℝ) : ℂ :=
  (-Complex.I * (K:ℂ) * (b:ℂ)) * ∑ i,
    (Real.exp (-((q i : ℝ)^2 * t)) : ℂ) * (z (j - q i) t + z (j + q i) t)

private theorem source_norm (j : ℤ) {t B : ℝ} (ht : 0 ≤ t) (cap : ∀ l, ‖z l t‖ ≤ B) :
    ‖source z q K b j t‖ ≤ (2 * |K| * |b| * Fintype.card ι) * B := by
  have term (i : ι) :
      ‖(Real.exp (-((q i : ℝ)^2 * t)) : ℂ) * (z (j - q i) t + z (j + q i) t)‖ ≤ B+B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) ht)))).trans
    exact (norm_add_le _ _).trans (add_le_add (cap _) (cap _))
  rw [source,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i _ => term i))) (by positivity)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

/-- If the entire family is bounded by M exp(2At), the heat equation
on each single row improves the bound to M/2 exp(2At). -/
private theorem halve (hz : Strip z q K b H) (init : ∀ j, z j 0 = 0)
    {M A : ℝ} (pos : 0 ≤ M) (rate : A = 2 * |K| * |b| * Fintype.card ι)
    (bound : ∀ l, ∀ x ∈ Icc 0 H, ‖z l x‖ ≤ M * Real.exp (2*A*x))
    (j : ℤ) (t : ℝ) (ht : t ∈ Icc 0 H) :
    ‖z j t‖ ≤ M/2 * Real.exp (2*A*t) := by
  let r := K^2 + (j:ℝ)^2
  let p (x : ℝ) := Real.exp (r * (x-t))
  have sub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have cp : Continuous p := by unfold p; fun_prop
  have cz : ContinuousOn (fun x => p x • z j x) (Icc 0 t) :=
    cp.continuousOn.smul ((hz.cont j).mono sub)
  have d (x : ℝ) (hx : x ∈ Ico 0 t) :
      HasDerivWithinAt (fun y => p y • z j y)
        (p x • source z q K b j x) (Ici x) x := by
    have dp : HasDerivAt p (p x * r) x := by
      simpa [p] using ((((hasDerivAt_id' x).sub_const t).const_mul r).exp)
    apply (dp.hasDerivWithinAt.smul (hz.law j x ⟨hx.1,hx.2.trans_le ht.2⟩)).congr_deriv
    unfold source r
    rw [smul_add, ← mul_smul, mul_neg, neg_smul]
    abel
  have cmp := image_norm_le_of_norm_deriv_right_le_deriv_boundary' cz d
    (B := fun x => M/2 * Real.exp (2*A*x)) (B' := fun x => A * (M * Real.exp (2*A*x)))
    (by simp only [init,smul_zero,norm_zero]; positivity)
    (by fun_prop)
    (fun x _ => by
      apply ((((hasDerivAt_id' x).const_mul (2*A)).exp.const_mul (M/2)).hasDerivWithinAt).congr_deriv
      ring)
    (fun x hx => by
      rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ p x from (Real.exp_pos _).le)]
      apply (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by unfold r; positivity)
          (sub_nonpos.mpr hx.2.le)))).trans
      rw [rate]
      exact source_norm j hx.1 (fun l => rate ▸ bound l x (sub ⟨hx.1,hx.2.le⟩)))
    (right_mem_Icc.mpr ht.1)
  simpa [p] using cmp

/-- No transverse transport can create a new longitudinal frequency. -/
theorem silent (hz : Strip z q K b H) (init : ∀ j, z j 0 = 0) :
    ∀ j, ∀ t ∈ Icc 0 H, z j t = 0 := by
  intro j t ht
  obtain ⟨M,cap⟩ := hz.bounded
  have pos := (norm_nonneg _).trans (cap j t ht)
  let A := 2 * |K| * |b| * Fintype.card ι
  have bound (n : ℕ) : ∀ l, ∀ x ∈ Icc 0 H, ‖z l x‖ ≤ M * (1/2)^n * Real.exp (2*A*x) := by
    induction n with
    | zero =>
      intro l x hx
      rw [pow_zero,mul_one]
      exact (cap l x hx).trans (le_mul_of_one_le_right pos (Real.one_le_exp_iff.mpr
        (mul_nonneg (by unfold A; positivity) hx.1)))
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact halve hz init (by positivity) rfl ih
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have zero := ge_of_tendsto' ((lim.const_mul M).mul_const (Real.exp (2*A*t)))
    (fun n => bound n j t ht)
  simpa using zero

end
end APulso.Slice.Strip
