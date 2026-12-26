import APulso.TransferTime

/-! A finite strip provides a lower comparison for the full positive
transfer recursion. The heat loss over the strip is paid once, while
the loss per transfer can be made arbitrarily small. -/

namespace APulso.Nine.Spread
open Set DrivenRows MeasureTheory
noncomputable section

def tent (M : ℕ) (m : ℤ) : ℝ := max 0 ((M:ℝ) - |(m:ℝ)|)

def retention (M : ℕ) : ℝ := ((M:ℝ)-1)/M

variable {a : ℝ → ℝ} {s t B H : ℝ} {M : ℕ}

theorem tent_nonneg (M : ℕ) (m : ℤ) : 0 ≤ tent M m := le_max_left _ _

theorem tent_support {m : ℤ} (h : 0 < tent M m) : |(m:ℝ)| < M :=
  sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))

theorem retention_pos (hM : 1 < (M:ℝ)) : 0 < retention M :=
  div_pos (sub_pos.mpr hM) (by linarith)

/-- Away from the vertex the tent is affine or convex. At the vertex
the neighbor average loses exactly one unit. -/
theorem tent_average (hM : 1 < (M:ℝ)) (m : ℤ) :
    retention M * tent M m ≤ (tent M (m-1) + tent M (m+1))/2 := by
  have p : 0 < (M:ℝ) := by linarith
  by_cases h : m = 0
  · subst m
    simp [retention,tent,max_eq_right (sub_nonneg.mpr hM.le)]
    field_simp
    linarith
  apply (mul_le_of_le_one_left (tent_nonneg M m)
    (show retention M ≤ 1 by rw [retention, div_le_iff₀ p]; linarith)).trans
  apply max_le (by have := tent_nonneg M (m-1); have := tent_nonneg M (m+1); positivity)
  have left := le_max_right (0:ℝ) ((M:ℝ) - |((m-1:ℤ):ℝ)|)
  have right := le_max_right (0:ℝ) ((M:ℝ) - |((m+1:ℤ):ℝ)|)
  unfold tent
  push_cast at *
  rcases lt_or_gt_of_ne h with neg|pos
  · have neg' : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith : (m:ℝ) ≤ 0)]
    rw [abs_of_nonpos (by linarith : (m:ℝ)-1 ≤ 0)] at left ⊢
    rw [abs_of_nonpos (by linarith : (m:ℝ)+1 ≤ 0)] at right ⊢
    linarith
  · have pos' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ (m:ℝ))]
    rw [abs_of_nonneg (by linarith : 0 ≤ (m:ℝ)-1)] at left ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ (m:ℝ)+1)] at right ⊢
    linarith

private theorem seed (ca : Continuous a) (ha : ∀ x, 0 ≤ a x) (sB : s < B) (BH : B ≤ H)
    (hit : ∃ x ∈ Icc s B, 0 < a x) (hM : 1 < (M:ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m, ∀ t ∈ Icc B H, c * tent M m ≤ pair a s M m t := by
  have hm (m : ℤ) := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr BH)
    (continuous ca s M m).continuousOn
  choose u hu low using hm
  let S := Finset.Icc (-(M:ℤ)) (M:ℤ)
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (fun m => pair a s M m (u m))
    (show S.Nonempty from ⟨0,Finset.mem_Icc.mpr (by omega)⟩)
  have range := Finset.mem_Icc.mp hi
  have pos := positive ca ha (sB.trans_le (hu i).1)
    (hit.imp (fun x hx => ⟨⟨hx.1.1,hx.1.2.trans (hu i).1⟩,hx.2⟩)) M i (by omega)
  have pm : 0 < (M:ℝ) := by linarith
  refine ⟨pair a s M i (u i)/M,div_pos pos pm,fun m t ht => ?_⟩
  rcases (tent_nonneg M m).eq_or_lt with zero|p
  · rw [← zero,mul_zero]
    exact nonneg ha (sB.le.trans ht.1) M m
  have mem : m ∈ S := by
    apply Finset.mem_Icc.mpr
    exact_mod_cast abs_le.mp (tent_support p).le
  have cap : tent M m ≤ M := max_le pm.le (sub_le_self _ (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left cap (div_pos pos pm).le).trans
    ((div_mul_cancel₀ _ pm.ne').le.trans ((hmin m mem).trans (low m ht)))

private theorem propagate {f : ℝ → ℝ} (cf : Continuous f) (p : ∀ x, s ≤ x → 0 ≤ f x)
    (sB : s ≤ B) (Bt : B ≤ t) {r D F : ℝ} (rd : r ≤ D) (nn : 0 ≤ F) (n : ℕ)
    (h : ∀ x ∈ Icc B t, Real.exp (D*(B-x)) * F *
      (Real.exp (-(x-s)) * volumeTerm s B n x) ≤ f x) :
    Real.exp (D*(B-t)) * F * volumeTerm s B (n+1) t ≤ response r s t f := by
  have cont : Continuous (fun x => Real.exp (r*(x-t)) * f x) := by fun_prop
  have cmp : Continuous (fun x => Real.exp (D*(B-t)) * F *
      (Real.exp (-(x-s)) * volumeTerm s B n x)) :=
    continuous_const.mul (Continuous.mul (by fun_prop) (volume_cont _ _ _))
  rw [← volume_step, ← intervalIntegral.integral_const_mul]
  apply le_trans (b := ∫ x in B..t, Real.exp (r*(x-t)) * f x)
  · apply intervalIntegral.integral_mono_on Bt (cmp.intervalIntegrable _ _)
      (cont.intervalIntegrable _ _)
    intro x hx
    have bound := mul_le_mul_of_nonneg_left (h x hx) (Real.exp_pos (r*(x-t))).le
    apply le_trans _ bound
    rw [← mul_assoc (Real.exp (r*(x-t))), ← mul_assoc (Real.exp (r*(x-t))), ← Real.exp_add]
    have := volume_nonneg s hx.1 n
    gcongr
    nlinarith [mul_le_mul_of_nonpos_right rd (sub_nonpos.mpr hx.2)]
  · apply intervalIntegral.integral_mono_interval sB Bt le_rfl _ (cont.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (Real.exp_pos _).le (p x hx.1.le)

/-- The exponential heat cost depends on the strip width and elapsed
time, independently of the number of subsequent transfers. -/
theorem early_bound (ca : Continuous a) (ha : ∀ x, 0 ≤ a x) (sB : s < B) (BH : B ≤ H)
    (hit : ∃ x ∈ Icc s B, 0 < a x) (hM : 1 < (M:ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ m, ∀ t ∈ Icc B H,
      Real.exp ((1+(M:ℝ)^2)*(B-t)) * (c * retention M ^ n * tent M m) *
        volumeTerm s B n t ≤ pair a s (M+n) m t := by
  obtain ⟨c,hc,hseed⟩ := seed ca ha sB BH hit hM
  have pr := retention_pos hM
  refine ⟨c,hc,?_⟩
  intro n
  induction n with
  | zero =>
    intro m t ht
    simp only [volumeTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      Nat.add_zero]
    exact (mul_le_of_le_one_left (mul_nonneg hc.le (tent_nonneg M m))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr ht.1)))).trans (hseed m t ht)
  | succ n ih =>
    intro m t ht
    rcases (tent_nonneg M m).eq_or_lt with zero|p
    · rw [← zero, mul_zero, mul_zero, zero_mul]
      exact nonneg ha (sB.le.trans ht.1) _ _
    have rate : 1+(m:ℝ)^2 ≤ 1+(M:ℝ)^2 :=
      add_le_add le_rfl (sq_le_sq.mpr ((tent_support p).le.trans (le_abs_self _)))
    rw [← Nat.add_assoc, step ca]
    apply propagate (transfer_cont (continuous ca s _) _)
      (fun x hx => feed_nonneg ha hx _ _) sB.le ht.1 rate (by positivity)
    intro x hx
    have hx' : x ∈ Icc B H := ⟨hx.1,hx.2.trans ht.2⟩
    have avg := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add (ih (m-1) x hx') (ih (m+1) x hx')) (by norm_num : (0:ℝ) ≤ 2))
      (Real.exp_pos (-(x-s))).le
    apply le_trans _ avg
    have v := volume_nonneg s hx.1 n
    have low := mul_le_mul_of_nonneg_left (tent_average hM m)
      (show 0 ≤ Real.exp (-(x-s)) * Real.exp ((1+(M:ℝ)^2)*(B-x)) *
        c * retention M ^ n * volumeTerm s B n x by positivity)
    rw [pow_succ (retention M)]
    linarith only [low]

end
end APulso.Nine.Spread
