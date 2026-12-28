import APulso.Slice

/-! A single cosine couples adjacent rows. If the initial symmetric
rows vanish out to distance m, then reaching the mean requires at
least m + 1 steps. Heat dissipation controls each successive step in
terms of the action, uniformly in both spatial frequencies. -/

namespace APulso.Slice
open Set
noncomputable section

variable {z : ℤ → ℝ → ℂ} {K N b H t : ℝ} {M A : ℝ → ℝ}

theorem Chain.paired (c : Chain z K N b H) : Chain (pair z) K N b H := by
  refine ⟨fun j => (c.cont j).add (c.cont (-j)), ?_⟩
  intro j x hx
  apply ((c.law j x hx).add (c.law (-j) x hx)).congr_deriv
  simp only [pair, Int.cast_neg, neg_mul, neg_sq, smul_add, mul_add]
  rw [show -j - 1 = -(j+1) by omega, show -j + 1 = -(j-1) by omega]
  abel

private theorem source_bound {U B : ℝ} {v w : ℂ}
    (wind : |b * Real.exp (-(N^2*t))| ≤ U) (left : ‖v‖ ≤ B) (right : ‖w‖ ≤ B) :
    ‖factor K N b t * (v+w)‖ ≤ |K| * U * B := by
  have hu := (abs_nonneg _).trans wind
  rw [factor, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  have add := (norm_add_le v w).trans (add_le_add left right)
  apply (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left wind (abs_nonneg K)) (by norm_num : (0:ℝ) ≤ 2))
    add (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

/- For the first step the source is at most 2 |K| M². Integrating
the square of this estimate would require a stronger hypothesis. -/
private theorem first_step (c : Chain z K N b H)
    (wind : ∀ x ∈ Icc 0 H, |b * Real.exp (-(N^2*x))| ≤ M x)
    (rows : ∀ j, ∀ x ∈ Icc 0 H, ‖z j x‖ ≤ 2 * M x)
    (start : A 0 = 0) (dA : ∀ x ∈ Icc 0 H, HasDerivAt A (M x ^ 2) x)
    (j : ℤ) (zero : z j 0 = 0) (ht : t ∈ Icc 0 H) :
    ‖z j t‖ ≤ 2 * |K| * A t := by
  let r := K^2 + ((j:ℝ)*N)^2
  let p (x : ℝ) := Real.exp (r * (x-t))
  let e (x : ℝ) := factor K N b x * (z (j-1) x + z (j+1) x)
  have sub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have cp : Continuous p := by unfold p; fun_prop
  have cz : ContinuousOn (fun x => p x • z j x) (Icc 0 t) :=
    cp.continuousOn.smul ((c.cont j).mono sub)
  have law (x : ℝ) (hx : x ∈ Ico 0 t) :
      HasDerivWithinAt (fun y => p y • z j y) (p x • e x) (Ici x) x := by
    have dp : HasDerivAt p (p x * r) x := by
      simpa [p] using ((((hasDerivAt_id' x).sub_const t).const_mul r).exp)
    apply (dp.hasDerivWithinAt.smul (c.law j x ⟨hx.1,hx.2.trans_le ht.2⟩)).congr_deriv
    unfold e r
    rw [smul_add, ← mul_smul, mul_neg, neg_smul]
    abel
  have cost (x : ℝ) (hx : x ∈ Ico 0 t) : ‖p x • e x‖ ≤ 2 * |K| * M x ^ 2 := by
    have mem := sub (show x ∈ Icc 0 t from ⟨hx.1,hx.2.le⟩)
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ p x from (Real.exp_pos _).le)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by unfold r; positivity)
        (sub_nonpos.mpr hx.2.le)))).trans
    apply (source_bound (K := K) (wind x mem) (rows (j-1) x mem) (rows (j+1) x mem)).trans
    exact le_of_eq (by ring)
  have cmp := image_norm_le_of_norm_deriv_right_le_deriv_boundary' cz law
    (B := fun x => 2 * |K| * A x) (B' := fun x => 2 * |K| * M x ^ 2)
    (by simp [zero,start])
    (fun x hx => ((dA x (sub hx)).const_mul _).continuousAt.continuousWithinAt)
    (fun x hx => ((dA x (sub ⟨hx.1,hx.2.le⟩)).const_mul _).hasDerivWithinAt)
    cost (right_mem_Icc.mpr ht.1)
  simpa [p] using cmp

/- For each further step the longitudinal heat loss absorbs the
factor K from transport. The squared norm costs M²/2 times the larger
squared norm of the two neighbors. -/
private theorem step_bound {U X : ℝ} {v w y : ℂ}
    (wind : |b * Real.exp (-(N^2*t))| ≤ U) (left : ‖v‖^2 ≤ X) (right : ‖w‖^2 ≤ X)
    (a : ℝ) :
    2 * inner ℝ y ((-(K^2+a^2)) • y + factor K N b t * (v+w)) ≤ U^2 / 2 * X := by
  let B := max ‖v‖ ‖w‖
  have b2 : B^2 ≤ X := by
    rcases le_total ‖v‖ ‖w‖ with h|h
    · simpa [B,max_eq_right h] using right
    · simpa [B,max_eq_left h] using left
  have size := source_bound (K := K) wind (le_max_left ‖v‖ ‖w‖) (le_max_right ‖v‖ ‖w‖)
  have cross := (real_inner_le_norm y _).trans (mul_le_mul_of_nonneg_left size (norm_nonneg _))
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have square := sq_nonneg (2 * |K| * ‖y‖ - U * B)
  rw [sub_sq, mul_pow, mul_pow, sq_abs] at square
  change inner ℝ y _ ≤ ‖y‖ * (|K| * U * B) at cross
  linarith only [cross, square, mul_le_mul_of_nonneg_left b2 (sq_nonneg U),
    mul_nonneg (sq_nonneg a) (sq_nonneg ‖y‖)]

private def bound (K : ℝ) (m : ℕ) (a : ℝ) :=
  8 * K^2 * a^(m+2) / (2^m * (m+2).factorial)

private theorem bound_step (m : ℕ) (d : HasDerivAt A (M t ^ 2) t) :
    HasDerivAt (fun x => bound K (m+1) (A x)) (M t ^ 2 / 2 * bound K m (A t)) t := by
  apply (((d.fun_pow (m+2+1)).const_mul (8 * K^2)).div_const
    (2^(m+1) * ((m+2+1).factorial:ℝ))).congr_deriv
  unfold bound
  rw [Nat.factorial_succ, pow_succ (2:ℝ)]
  push_cast
  field_simp

private theorem propagate (c : Chain z K N b H)
    (wind : ∀ x ∈ Icc 0 H, |b * Real.exp (-(N^2*x))| ≤ M x)
    (rows : ∀ j, ∀ x ∈ Icc 0 H, ‖z j x‖ ≤ 2 * M x)
    (start : A 0 = 0) (dA : ∀ x ∈ Icc 0 H, HasDerivAt A (M x ^ 2) x)
    (m : ℕ) (silent : ∀ j : ℤ, |j| ≤ (m:ℤ) → z j 0 = 0) (n : ℕ)
    (j : ℤ) (near : |j| + (n:ℤ) ≤ (m:ℤ)) (ht : t ∈ Icc 0 H) :
    ‖z j t‖^2 ≤ bound K n (A t) := by
  induction n generalizing t j with
  | zero =>
    have est := first_step c wind rows start dA j (silent j (by omega)) ht
    apply (pow_le_pow_left₀ (norm_nonneg _) est 2).trans
    rw [mul_pow, mul_pow, sq_abs]
    norm_num [bound, Nat.factorial]
    exact le_of_eq (by ring)
  | succ n ih =>
    have db (x : ℝ) (hx : x ∈ Icc 0 H) := bound_step (K := K) n (dA x hx)
    apply image_le_of_deriv_right_le_deriv_boundary ((c.cont j).norm.pow 2)
      (fun x hx => (c.law j x hx).norm_sq) (B := fun x => bound K (n+1) (A x))
      (B' := fun x => M x ^ 2 / 2 * bound K n (A x)) _
      (fun x hx => (db x hx).continuousAt.continuousWithinAt)
      (fun x hx => (db x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) _ ht
    · simp [silent j (by omega), bound, start]
    · intro x hx
      have mem : x ∈ Icc 0 H := ⟨hx.1,hx.2.le⟩
      rw [← le_sub_iff_add_le, abs_le] at near
      exact step_bound (wind x mem)
        (ih (j-1) (by rw [← le_sub_iff_add_le, abs_le]; omega) mem)
        (ih (j+1) (by rw [← le_sub_iff_add_le, abs_le]; omega) mem)
        ((j:ℝ)*N)

theorem Chain.control (c : Chain z K N b H) (hH : 0 ≤ H) (cm : ContinuousOn M (Icc 0 H))
    (wind : ∀ t ∈ Icc 0 H, |b * Real.exp (-(N^2*t))| ≤ M t)
    (row : ∀ j, ∀ t ∈ Icc 0 H, ‖z j t‖ ≤ 2 * M t)
    (m : ℕ) (silent : ∀ j : ℤ, |j| ≤ (m:ℤ) → z j 0 = 0) (n : ℕ)
    (j : ℤ) (near : |j| + (n:ℤ) ≤ (m:ℤ)) :
    let A := ∫ t in 0..H, M t ^ 2
    ‖z j H‖ ^ 2 ≤ 8 * K^2 * A^(n+2) / (2^n * (n+2).factorial) := by
  let W := IccExtend hH (fun t : Icc 0 H => M t ^ 2)
  have cw : Continuous W := (continuousOn_iff_continuous_domRestrict.mp
    (cm.pow 2)).Icc_extend'
  have agree (t : ℝ) (ht : t ∈ Icc 0 H) : W t = M t ^ 2 := IccExtend_of_mem hH _ ht
  let A (t : ℝ) := ∫ x in 0..t, W x
  have dA (t : ℝ) (ht : t ∈ Icc 0 H) : HasDerivAt A (M t ^ 2) t := by
    rw [← agree t ht]
    exact intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable 0 t)
      cw.stronglyMeasurable.stronglyMeasurableAtFilter cw.continuousAt
  have finish : A H = ∫ t in 0..H, M t ^ 2 :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hH]; exact agree)
  have est := propagate c wind row (by simp [A]) dA m silent n j near (right_mem_Icc.mpr hH)
  rw [bound,finish] at est
  exact est

/-- An initially quiet symmetric band controls the actual signed central
row. With bounded action, its size relative to |K| decays with the band
width, uniformly in the wind frequency and observation time. -/
theorem Chain.warning (c : Chain z K N b H) (hH : 0 ≤ H) (cm : ContinuousOn M (Icc 0 H))
    (wind : ∀ t ∈ Icc 0 H, |b * Real.exp (-(N^2*t))| ≤ M t)
    (row : ∀ j, ∀ t ∈ Icc 0 H, ‖z j t‖ ≤ M t)
    (m : ℕ) (silent : ∀ j : ℤ, |j| ≤ (m:ℤ) → pair z j 0 = 0) :
    let A := ∫ t in 0..H, M t ^ 2
    ‖z 0 H‖ ^ 2 ≤ 2 * K^2 * A^2 * (A/2)^m / (m+2).factorial := by
  have cap (j : ℤ) (t : ℝ) (ht : t ∈ Icc 0 H) : ‖pair z j t‖ ≤ 2 * M t := by
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (row j t ht) (row (-j) t ht))
  have est := c.paired.control hH cm wind cap m silent m 0 (by simp)
  dsimp only at est
  rw [pair, neg_zero, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num),
    pow_add (∫ t in 0..H, M t ^ 2)] at est
  dsimp only
  rw [div_pow]
  field_simp at est ⊢
  linarith only [est]

end
end APulso.Slice
