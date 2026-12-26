import APulso.OrderSpread

/-! The available transport after time d is the integral of the decaying
horizontal amplitude. Iteration gives factorial bounds in that clock. -/

namespace APulso.Nine.Spread
open Set DrivenRows MeasureTheory
noncomputable section

def clock (s d t : ℝ) := Real.exp (-(d-s)) - Real.exp (-(t-s))

def volumeTerm (s d : ℝ) (n : ℕ) (t : ℝ) := clock s d t ^ n / n.factorial

variable {a : ℝ → ℝ} {s t d H : ℝ}

theorem clock_nonneg (s : ℝ) (dt : d ≤ t) : 0 ≤ clock s d t :=
  sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))

theorem volume_nonneg (s : ℝ) (dt : d ≤ t) (n : ℕ) : 0 ≤ volumeTerm s d n t :=
  div_nonneg (pow_nonneg (clock_nonneg s dt) _) (by positivity)

theorem volume_cont (s d : ℝ) (n : ℕ) : Continuous (volumeTerm s d n) := by
  unfold volumeTerm clock
  fun_prop

theorem volume_step (s d t : ℝ) (n : ℕ) :
    (∫ x in d..t, Real.exp (-(x-s)) * volumeTerm s d n x) = volumeTerm s d (n+1) t := by
  have der (x : ℝ) : HasDerivAt (clock s d) (Real.exp (-(x-s))) x := by
    unfold clock
    simpa using (((hasDerivAt_id' x).sub_const s).neg.exp.const_sub
      (Real.exp (-(d-s))))
  have h (x : ℝ) : HasDerivAt (volumeTerm s d (n+1))
      (Real.exp (-(x-s)) * volumeTerm s d n x) x := by
    apply (((der x).pow (n+1)).div_const ((n+1).factorial : ℝ)).congr_deriv
    simp only [volumeTerm,Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.add_sub_cancel]
    field_simp
  have c : Continuous (fun x => Real.exp (-(x-s)) * volumeTerm s d n x) :=
    Continuous.mul (by fun_prop) (volume_cont _ _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (c.intervalIntegrable d t)]
  simp [volumeTerm,clock]

theorem feed_nonneg (ha : ∀ x, 0 ≤ a x) (st : s ≤ t) (n : ℕ) (m : ℤ) :
    0 ≤ transfer s (pair a s n) m t :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg
    (add_nonneg (nonneg ha st n _) (nonneg ha st n _)) (by norm_num))

private theorem bounded (ca : Continuous a) (ha : ∀ x, 0 ≤ a x)
    (st : s ≤ H) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ m, ∀ x ∈ Icc s H, order a s n m x ≤ K := by
  induction n with
  | zero =>
    have ci : Continuous (input a s) := by unfold input; fun_prop
    have pos (x : ℝ) : 0 ≤ input a s x := by have := ha x; unfold input; positivity
    have h := intervalIntegral.integral_nonneg (μ := volume) (f := input a s) st (fun x _ => pos x)
    refine ⟨_,h,fun m x hx => ?_⟩
    rw [order]
    split
    · apply (response_bounds hx.1 (by positivity : 0 ≤ 1+(m:ℝ)^2)
        ci.continuousOn (fun y _ => pos y)).2.trans
      exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall pos) (ci.intervalIntegrable s H)
    exact h
  | succ n ih =>
    obtain ⟨K,k,hk⟩ := ih
    refine ⟨K*(H-s),mul_nonneg k (sub_nonneg.mpr st),fun m x hx => ?_⟩
    rw [order]
    have pos (y : ℝ) (hy : y ∈ Icc s x) : 0 ≤ transfer s (order a s n) m y :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg
        (add_nonneg (order_nonneg ha hy.1 n _) (order_nonneg ha hy.1 n _)) (by norm_num))
    have cc := transfer_cont (s := s) (order_cont ca s n) m
    apply (response_bounds hx.1 (by positivity : 0 ≤ 1+(m:ℝ)^2) cc.continuousOn pos).2.trans
    apply le_trans (b := ∫ _ in s..x, K)
    · apply intervalIntegral.integral_mono_on hx.1 (cc.intervalIntegrable s x)
        intervalIntegrable_const
      intro y hy
      have hy' : y ∈ Icc s H := ⟨hy.1,hy.2.trans hx.2⟩
      unfold transfer
      apply (mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left k (Real.exp_le_one_iff.mpr (by linarith [hy.1])))
      linarith [hk (m-1) y hy', hk (m+1) y hy']
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) k

/-- A late input has only the transport available after d, even for
an arbitrarily large fixed starting order j. -/
theorem late_bound (ca : Continuous a) (ha : ∀ x, 0 ≤ a x)
    (sd : s ≤ d) (dh : d ≤ H) (zero : EqOn a 0 (Icc s d)) (j : ℕ) :
    ∃ K : ℝ, ∀ n : ℕ, ∀ m, ∀ t ∈ Icc d H,
      pair a s (j+n) m t ≤ K * volumeTerm s d n t := by
  obtain ⟨A,_,hA⟩ := bounded ca ha (sd.trans dh) j
  obtain ⟨B,_,hB⟩ := bounded ca ha (sd.trans dh) (j+1)
  refine ⟨A+B,?_⟩
  intro n
  induction n with
  | zero =>
    intro m t ht
    have h : t ∈ Icc s H := ⟨sd.trans ht.1,ht.2⟩
    simpa [volumeTerm,pair] using add_le_add (hA m t h) (hB m t h)
  | succ n ih =>
    intro m t ht
    let F := transfer s (pair a s (j+n)) m
    have cF : Continuous F := transfer_cont (continuous ca s _) m
    have early : (∫ x in s..d, F x) = 0 := by
      have h : EqOn F (fun _ => 0) (uIcc s d) := by
        rw [uIcc_of_le sd]
        intro x hx
        simp [F, transfer, pair, order_before zero hx]
      rw [intervalIntegral.integral_congr h]
      simp
    have st := sd.trans ht.1
    rw [← Nat.add_assoc, step ca]
    apply (response_bounds st (by positivity : 0 ≤ 1+(m:ℝ)^2) cF.continuousOn
      (fun x hx => feed_nonneg ha hx.1 _ _)).2.trans
    rw [← intervalIntegral.integral_add_adjacent_intervals (cF.intervalIntegrable s d)
      (cF.intervalIntegrable d t), early, zero_add, ← volume_step,
      ← intervalIntegral.integral_const_mul]
    have cc : Continuous (fun x => (A+B) * (Real.exp (-(x-s)) * volumeTerm s d n x)) :=
      continuous_const.mul (Continuous.mul (by fun_prop) (volume_cont _ _ _))
    apply intervalIntegral.integral_mono_on ht.1 (cF.intervalIntegrable _ _)
      (cc.intervalIntegrable _ _)
    intro x hx
    have hx' : x ∈ Icc d H := ⟨hx.1,hx.2.trans ht.2⟩
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith [ih (m-1) x hx', ih (m+1) x hx']

end
end APulso.Nine.Spread
