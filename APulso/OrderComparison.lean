import APulso.OrderSpread

/-! Compare each finite transfer order of a nonnegative profile to one
path alternating between low rows. Short support then separates orders. -/

namespace APulso.Nine.Spread
open Set DrivenRows MeasureTheory
noncomputable section

variable {a : ℝ → ℝ} {s H t r : ℝ}

private theorem compare_heat {f g : ℝ → ℝ} {x y K R : ℝ}
    (cf : Continuous f) (cg : Continuous g) (sx : s ≤ x) (xy : x ≤ y) (yh : y ≤ H)
    (pg : ∀ u ∈ Icc s y, 0 ≤ g u) (pk : 0 ≤ K)
    (m : ℤ) (lo : 0 ≤ R) (hi : R ≤ 2) (h : ∀ u ∈ Icc s x, f u ≤ K * g u) :
    response (1+(m:ℝ)^2) s x f ≤ K / Real.exp (2*(s-H)) * response R s y g := by
  have cc : Continuous (fun u => Real.exp ((1+(m:ℝ)^2)*(u-x)) * f u) := by fun_prop
  have sy := sx.trans xy
  apply le_trans (b := K * ∫ u in s..x, g u)
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on sx (cc.intervalIntegrable s x)
      ((cg.const_mul _).intervalIntegrable s x)
    intro u hu
    apply (mul_le_mul_of_nonneg_left (h u hu) (Real.exp_pos _).le).trans
    exact mul_le_of_le_one_left (mul_nonneg pk (pg u ⟨hu.1,hu.2.trans xy⟩))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr hu.2)))
  have mono : (∫ u in s..x, g u) ≤ ∫ u in s..y, g u := by
    apply intervalIntegral.integral_mono_interval le_rfl sx xy _ (cg.intervalIntegrable s y)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using pg u ⟨hu.1.le,hu.2⟩
  apply (mul_le_mul_of_nonneg_left mono pk).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pk
  rw [mul_comm]
  apply le_trans _ (response_bounds sy lo cg.continuousOn pg).1
  apply mul_le_mul_of_nonneg_right _ (intervalIntegral.integral_nonneg sy pg)
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonpos_right hi (sub_nonpos.mpr sy)]

private def pivot (n : ℕ) : ℤ := 1 - (n:ℤ)%2

private theorem comparison (s H : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a, Continuous a → (∀ x, 0 ≤ a x) →
      ∀ m x y, s ≤ x → x ≤ y → y ≤ H → order a s n m x ≤ C * order a s n (pivot n) y := by
  induction n with
  | zero =>
    refine ⟨1 / Real.exp (2*(s-H)),by positivity,?_⟩
    intro a ca ha m x y sx xy yh
    by_cases hm : m = 1 ∨ m = -1
    · have cc : Continuous (input a s) := by unfold input; fun_prop
      have pos (u : ℝ) (_ : u ∈ Icc s y) : 0 ≤ input a s u := by
        have := ha u
        unfold input
        positivity
      rw [order, if_pos hm, order, if_pos (by left; rfl)]
      exact compare_heat cc cc sx xy yh pos (by norm_num) m (by norm_num [pivot])
        (by norm_num [pivot]) (fun _ _ => by simp)
    rw [order,if_neg hm]
    exact mul_nonneg (by positivity) (order_nonneg ha (sx.trans xy) _ _)
  | succ n ih =>
    obtain ⟨C,hc,bound⟩ := ih
    refine ⟨(2*C)/Real.exp (2*(s-H)),by positivity,?_⟩
    intro a ca ha m x y sx xy yh
    have cc := transfer_cont (s := s) (order_cont ca s n)
    have pj : pivot (n+1) = 0 ∨ pivot (n+1) = 1 := by unfold pivot; omega
    have pg (u : ℝ) (hu : u ∈ Icc s y) : 0 ≤ transfer s (order a s n) (pivot (n+1)) u :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg
        (add_nonneg (order_nonneg ha hu.1 n _) (order_nonneg ha hu.1 n _)) (by norm_num))
    rw [order, order]
    apply compare_heat (cc m) (cc _) sx xy yh pg (by positivity) m (by positivity)
      (by rcases pj with h|h <;> norm_num [h])
    intro u hu
    have h (i : ℤ) := bound a ca ha i u u hu.1 le_rfl ((hu.2.trans xy).trans yh)
    have hit : order a s n (pivot n) u ≤ order a s n (pivot (n+1)-1) u +
        order a s n (pivot (n+1)+1) u := by
      by_cases e : pivot n = pivot (n+1)-1
      · rw [e]
        exact le_add_of_nonneg_right (order_nonneg ha hu.1 n _)
      rw [show pivot n = pivot (n+1)+1 by unfold pivot at *; omega]
      exact le_add_of_nonneg_left (order_nonneg ha hu.1 n _)
    unfold transfer
    rw [mul_left_comm (2*C)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [h (m-1), h (m+1), mul_le_mul_of_nonneg_left hit hc.le]

/-- Each later row is smaller by a power of the remaining time,
relative to the given even order at the observed row. -/
theorem short_bounds (s H : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a, Continuous a → (∀ x, 0 ≤ a x) →
      ∀ r ∈ Icc s H, EqOn a 0 (Icc s r) → ∀ k : ℕ, ∀ m, ∀ t ∈ Icc s H,
      order a s (2*j+k) m t ≤ (H-r)^k * C * order a s (2*j) 1 H := by
  obtain ⟨C,hc,bound⟩ := comparison s H (2*j)
  refine ⟨C,hc,?_⟩
  intro a ca ha r hr early k
  induction k with
  | zero =>
    intro m t ht
    simpa [pivot] using bound a ca ha m t H ht.1 ht.2 le_rfl
  | succ k ih =>
    intro m t ht
    let B := (H-r)^k * C * order a s (2*j) 1 H
    have pos := order_nonneg ha (hr.1.trans hr.2) (2*j) 1
    have p : 0 ≤ B := by unfold B; have := sub_nonneg.mpr hr.2; positivity
    rw [pow_succ, show (H-r)^k * (H-r) * C * order a s (2*j) 1 H = (H-r)*B by unfold B; ring]
    rcases le_total t r with h|h
    · rw [order_before early ⟨ht.1,h⟩]
      exact mul_nonneg (sub_nonneg.mpr hr.2) p
    let F := transfer s (order a s (2*j+k)) m
    have cF : Continuous F := transfer_cont (order_cont ca s _) m
    have no : (∫ x in s..r, F x) = 0 := by
      have eq : EqOn F (fun _ => 0) (uIcc s r) := by
        rw [uIcc_of_le hr.1]
        intro x hx
        simp [F, transfer, order_before early hx]
      rw [intervalIntegral.integral_congr eq]
      simp
    rw [← Nat.add_assoc, order]
    have pf (x : ℝ) (hx : x ∈ Icc s t) : 0 ≤ F x := mul_nonneg (Real.exp_pos _).le
      (div_nonneg (add_nonneg (order_nonneg ha hx.1 _ _) (order_nonneg ha hx.1 _ _))
        (by norm_num))
    apply (response_bounds ht.1 (by positivity : 0 ≤ 1+(m:ℝ)^2) cF.continuousOn pf).2.trans
    rw [← intervalIntegral.integral_add_adjacent_intervals (cF.intervalIntegrable s r)
      (cF.intervalIntegrable r t), no, zero_add]
    apply le_trans (b := ∫ _ in r..t, B)
    · apply intervalIntegral.integral_mono_on h (cF.intervalIntegrable _ _) intervalIntegrable_const
      intro x hx
      have hx' : x ∈ Icc s H := ⟨hr.1.trans hx.1,hx.2.trans ht.2⟩
      apply (mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left p (Real.exp_le_one_iff.mpr (by linarith [hx'.1])))
      unfold B
      linarith [ih (m-1) x hx',ih (m+1) x hx']
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 _) p

end
end APulso.Nine.Spread
