import APulso.KickOrders

/-! Positivity and propagation in the transfer recursion, with all
complex phases removed. Two adjacent orders cover both row parities. -/

namespace APulso.Nine
open Set DrivenRows MeasureTheory
noncomputable section

variable {a b : ℝ → ℝ} {s t d H : ℝ}

private theorem response_of_mix (ca : Continuous a) (cb : Continuous b) (p q r s t : ℝ) :
    response r s t (mix p q a b) = p * response r s t a + q * response r s t b := by
  have cc (k : ℝ) {f : ℝ → ℝ} (cf : Continuous f) :
      Continuous (fun x => k * (Real.exp (r*(x-t)) * f x)) := by fun_prop
  unfold response
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((cc p ca).intervalIntegrable _ _) ((cc q cb).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  unfold mix
  ring

theorem order_mix (ca : Continuous a) (cb : Continuous b) (p q s : ℝ) (n : ℕ) (m : ℤ) (t : ℝ) :
    order (mix p q a b) s n m t = p * order a s n m t + q * order b s n m t := by
  induction n generalizing m t with
  | zero =>
    have eq : input (mix p q a b) s = mix p q (input a s) (input b s) := by
      funext x
      unfold input mix
      ring
    simp only [order,eq]
    split
    · exact response_of_mix (by unfold input; fun_prop) (by unfold input; fun_prop) _ _ _ _ _
    · ring
  | succ n ih =>
    have eq : transfer s (order (mix p q a b) s n) m =
        mix p q (transfer s (order a s n) m) (transfer s (order b s n) m) := by
      funext x
      simp only [mix,transfer,ih]
      ring
    simp only [order,eq]
    exact response_of_mix (transfer_cont (order_cont ca s n) _)
      (transfer_cont (order_cont cb s n) _) _ _ _ _ _

theorem order_sub (ca : Continuous a) (cb : Continuous b) (s : ℝ) (n : ℕ) (m : ℤ) (t : ℝ) :
    order (a-b) s n m t = order a s n m t - order b s n m t := by
  have eq : mix 1 (-1) a b = a-b := by funext x; simp [mix, sub_eq_add_neg]
  simpa [eq,sub_eq_add_neg] using order_mix ca cb 1 (-1) s n m t

theorem order_nonneg (ha : ∀ x, 0 ≤ a x) (st : s ≤ t) (n : ℕ) (m : ℤ) :
    0 ≤ order a s n m t := by
  induction n generalizing m t with
  | zero =>
    rw [order]
    split
    · apply intervalIntegral.integral_nonneg st
      intro x _
      have := ha x
      unfold input
      positivity
    · exact le_rfl
  | succ n ih =>
    rw [order]
    apply intervalIntegral.integral_nonneg st
    intro x hx
    unfold transfer
    have := ih hx.1 (m-1)
    have := ih hx.1 (m+1)
    positivity

theorem order_before (zero : EqOn a 0 (Icc s d)) (ht : t ∈ Icc s d) (n : ℕ) (m : ℤ) :
    order a s n m t = 0 := by
  have clear {t : ℝ} (st : s ≤ t) (m : ℤ) (f : ℝ → ℝ) (h : ∀ x ∈ Icc s t, f x = 0) :
      response (1+(m:ℝ)^2) s t f = 0 := by
    unfold response
    have eq : EqOn (fun x => Real.exp ((1+(m:ℝ)^2)*(x-t)) * f x) (fun _ => 0) (uIcc s t) := by
      rw [uIcc_of_le st]
      intro x hx
      simp [h x hx]
    rw [intervalIntegral.integral_congr eq]
    simp
  induction n generalizing m t with
  | zero =>
    rw [order, clear ht.1 m _ (fun x hx => by simp [input, zero (show x ∈ Icc s d from
      ⟨hx.1,hx.2.trans ht.2⟩)])]
    simp
  | succ n ih =>
    rw [order]
    apply clear ht.1 m
    intro x hx
    have hx' : x ∈ Icc s d := ⟨hx.1,hx.2.trans ht.2⟩
    simp [transfer, ih hx']

namespace Spread

/-- Group the two parities for comparison by positive kernels. -/
def pair (a : ℝ → ℝ) (s : ℝ) (n : ℕ) (m : ℤ) (t : ℝ) :=
  order a s n m t + order a s (n+1) m t

theorem continuous (ca : Continuous a) (s : ℝ) (n : ℕ) (m : ℤ) :
    Continuous (pair a s n m) := (order_cont ca s n m).add (order_cont ca s (n+1) m)

theorem nonneg (ha : ∀ x, 0 ≤ a x) (st : s ≤ t) (n : ℕ) (m : ℤ) :
    0 ≤ pair a s n m t := add_nonneg (order_nonneg ha st n m) (order_nonneg ha st _ m)

theorem step (ca : Continuous a) (s : ℝ) (n : ℕ) (m : ℤ) (t : ℝ) :
    pair a s (n+1) m t = response (1+(m:ℝ)^2) s t (transfer s (pair a s n) m) := by
  have cc (j : ℕ) :
      Continuous (fun x => Real.exp ((1+(m:ℝ)^2)*(x-t)) * transfer s (order a s j) m x) :=
    Continuous.mul (by fun_prop) (transfer_cont (order_cont ca s j) m)
  change response (1+(m:ℝ)^2) s t (transfer s (order a s n) m) +
    response (1+(m:ℝ)^2) s t (transfer s (order a s (n+1)) m) = _
  unfold response
  rw [← intervalIntegral.integral_add ((cc n).intervalIntegrable s t)
    ((cc (n+1)).intervalIntegrable s t)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [transfer, pair]
  ring

private theorem reached {w : ℤ → ℝ → ℝ} (cw : ∀ m, Continuous (w m))
    (pos : ∀ i x, s ≤ x → 0 ≤ w i x) (st : s < t) (m : ℤ)
    (hit : 0 < w (m-1) t ∨ 0 < w (m+1) t) :
    0 < response (1+(m:ℝ)^2) s t (transfer s w m) := by
  have cf : Continuous (fun x => Real.exp ((1+(m:ℝ)^2)*(x-t)) * transfer s w m x) :=
    Continuous.mul (by fun_prop) (transfer_cont cw m)
  unfold response
  apply intervalIntegral.integral_pos st cf.continuousOn
  · intro x hx
    unfold transfer
    have := pos (m-1) x hx.1.le
    have := pos (m+1) x hx.1.le
    positivity
  · refine ⟨t,right_mem_Icc.mpr st.le,?_⟩
    unfold transfer
    have l := pos (m-1) t st.le
    have r := pos (m+1) t st.le
    rcases hit with h|h <;> positivity

/-- After n transfers every row of the inner strip is positive in
one of the orders n and n+1. -/
theorem positive (ca : Continuous a) (ha : ∀ x, 0 ≤ a x) (st : s < t)
    (hit : ∃ x ∈ Icc s t, 0 < a x) (n : ℕ) (m : ℤ) (hm : -(n:ℤ)-1 ≤ m ∧ m ≤ n+1) :
    0 < pair a s n m t := by
  induction n generalizing m with
  | zero =>
    have start (i : ℤ) (hi : i = 1 ∨ i = -1) : 0 < order a s 0 i t := by
      rw [order, if_pos hi]
      apply intervalIntegral.integral_pos st (by unfold input; fun_prop)
      · intro x _
        have := ha x
        unfold input
        positivity
      · obtain ⟨x,hx,h⟩ := hit
        exact ⟨x,hx,by unfold input; positivity⟩
    by_cases h : m = 1 ∨ m = -1
    · exact add_pos_of_pos_of_nonneg (start m h) (order_nonneg ha st.le _ _)
    apply add_pos_of_nonneg_of_pos (order_nonneg ha st.le _ _)
    rw [order]
    exact reached (order_cont ca s 0) (fun i x hx => order_nonneg ha hx 0 i) st m
      (Or.inl (start _ (by omega)))
  | succ n ih =>
    rw [step ca]
    apply reached (continuous ca s n) (fun i x hx => nonneg ha hx n i) st m
    by_cases h : m ≤ 0
    · exact Or.inr (ih _ (by omega))
    exact Or.inl (ih _ (by omega))

end Spread
end
end APulso.Nine
