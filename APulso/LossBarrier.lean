import Toromi.GlobalControlTime

/-! A backward test for damped Hilbert-space rows.  The moving threshold
q and its integrating factor p cancel all terms in the derivative of
p (D - q E) except a negative square and the prescribed source cost.
Passing from finite sums to the whole system needs continuity of D,
but no differentiation of an infinite energy sum. -/

namespace APulso.Backward
open Toromi.GlobalControl Set MeasureTheory Filter
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s t K : ℝ}

private theorem weights (s U : ℝ) (hk : 0 < K) :
    ∃ p q : ℝ → ℝ, q s = U ∧ (∀ x, 0 < p x) ∧
      (∀ x, HasDerivAt q (K * q x) x) ∧
      (∀ x, HasDerivAt p (p x * (2 * q x - K)) x) := by
  let q (x : ℝ) := U * Real.exp (K * (x-s))
  have dq (x : ℝ) : HasDerivAt q (K * q x) x := by
    apply (((((hasDerivAt_id' x).sub_const s).const_mul K).exp).const_mul U).congr_deriv
    dsimp [q]
    ring
  refine ⟨fun x => Real.exp ((2/K) * q x - K*x), q, by simp [q], fun _ => Real.exp_pos _, dq,?_⟩
  intro x
  apply ((((dq x).const_mul (2/K)).sub ((hasDerivAt_id' x).const_mul K)).exp).congr_deriv
  simp only [Pi.sub_apply]
  field_simp

private theorem row_bound {p q : ℝ → ℝ} {z : ℝ → E} {x r : ℝ} {b : E}
    (pos : 0 < p x) (dq : HasDerivAt q (K * q x) x)
    (dp : HasDerivAt p (p x * (2 * q x - K)) x)
    (law : HasDerivWithinAt z ((-r) • z x + b) (Ici x) x) :
    ∃ d, HasDerivWithinAt (fun y => p y * ((r - q y) * ‖z y‖ ^ 2)) d (Ici x) x ∧
      d ≤ p x * (‖b‖ ^ 2 - K * (r * ‖z x‖ ^ 2)) := by
  refine ⟨_,dp.hasDerivWithinAt.mul (((dq.const_sub r).hasDerivWithinAt).mul law.norm_sq),?_⟩
  have square := sq_nonneg ‖(r - q x) • z x - b‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at square
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left (add_nonneg square
    (mul_nonneg (sq_nonneg (r-q x)) (sq_nonneg ‖z x‖))) pos.le]

variable {r : ι → ℝ} {z b : ι → ℝ → E} {D : ℝ → ℝ}

private theorem integrate_rows (S : Finset ι) (st : s ≤ t)
    (cont : ∀ i, ContinuousOn (z i) (Icc s t)) (cd : ContinuousOn D (Icc s t))
    (law : ∀ x ∈ Ico s t, ∀ i, HasDerivWithinAt (z i) ((-r i) • z i x + b i x) (Ici x) x)
    (cost : ∀ x ∈ Ico s t, (∑ i ∈ S, ‖b i x‖ ^ 2) ≤ K * D x)
    {p q : ℝ → ℝ} (hp : ∀ x, 0 < p x) (dq : ∀ x, HasDerivAt q (K * q x) x)
    (dp : ∀ x, HasDerivAt p (p x * (2 * q x - K)) x) :
    (∑ i ∈ S, p t * ((r i - q t) * ‖z i t‖ ^ 2)) +
      (∫ x in s..t, ∑ i ∈ S, p x * K * (r i * ‖z i x‖ ^ 2)) ≤
    (∑ i ∈ S, p s * ((r i - q s) * ‖z i s‖ ^ 2)) +
      ∫ x in s..t, p x * K * D x := by
  have cp : Continuous p := continuous_iff_continuousAt.mpr (fun x => (dp x).continuousAt)
  have cq : Continuous q := continuous_iff_continuousAt.mpr (fun x => (dq x).continuousAt)
  let F (i : ι) (x : ℝ) := p x * ((r i - q x) * ‖z i x‖ ^ 2)
  let A (x : ℝ) := p x * K * D x
  let B (x : ℝ) := ∑ i ∈ S, p x * K * (r i * ‖z i x‖ ^ 2)
  have cF : ContinuousOn (fun x => ∑ i ∈ S, F i x) (Icc s t) := by
    unfold F
    fun_prop
  have cA : ContinuousOn A (Icc s t) := by unfold A; fun_prop
  have cB : ContinuousOn B (Icc s t) := by unfold B; fun_prop
  have h := integrate_upper st cF (cA.sub cB) (by
    intro x hx
    choose d hd bd using fun i => row_bound (hp x) (dq x) (dp x) (law x hx i)
    refine ⟨_,HasDerivWithinAt.fun_sum (u := S) (A := F) (A' := d) (fun i _ => hd i),?_⟩
    have le := Finset.sum_le_sum (s := S) (fun i _ => bd i)
    dsimp only [A,B,Pi.sub_apply]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at le ⊢
    linarith only [le,mul_le_mul_of_nonneg_left (cost x hx) (hp x).le])
  simp only [Pi.sub_apply] at h
  rw [intervalIntegral.integral_sub (cA.intervalIntegrable_of_Icc st)
    (cB.intervalIntegrable_of_Icc st)] at h
  rw [← add_sub_assoc] at h
  exact le_sub_iff_add_le.mp h

variable [Countable ι]

/-- A nonzero row at the initial time forbids exact extinction of
the entire field by the terminal time. The coupling may be
time-dependent. Only its energy cost enters this conclusion. -/
theorem initial_zero (st : s ≤ t) (hk : 0 < K) (rate : ∀ i, 0 ≤ r i)
    (cont : ∀ i, ContinuousOn (z i) (Icc s t)) (cd : ContinuousOn D (Icc s t))
    (diss : ∀ x ∈ Icc s t, HasSum (fun i => r i * ‖z i x‖ ^ 2) (D x))
    (law : ∀ x ∈ Ico s t, ∀ i, HasDerivWithinAt (z i) ((-r i) • z i x + b i x) (Ici x) x)
    (cost : ∀ x ∈ Ico s t, ∀ S : Finset ι, (∑ i ∈ S, ‖b i x‖ ^ 2) ≤ K * D x)
    (zero : ∀ i, z i t = 0) : ∀ i, z i s = 0 := by
  classical
  intro j
  by_contra bad
  have ds := diss s (left_mem_Icc.mpr st)
  have nn : 0 ≤ D s := ds.nonneg (fun i => mul_nonneg (rate i) (sq_nonneg _))
  have pos := sq_pos_of_pos (norm_pos_iff.mpr bad)
  let U := (D s + 1) / ‖z j s‖ ^ 2
  have up : 0 < U := div_pos (by linarith) pos
  obtain ⟨p,q,qs,hp,dq,dp⟩ := weights s U hk
  let μ := volume.restrict (Ioc s t)
  have mem : ∀ᵐ x ∂μ, x ∈ Icc s t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ⟨hx.1.le,hx.2⟩
  let W (i : ι) (x : ℝ) := p x * K * (r i * ‖z i x‖ ^ 2)
  let B (x : ℝ) := p x * K * D x
  have cp : Continuous p := continuous_iff_continuousAt.mpr (fun x => (dp x).continuousAt)
  have cw (i : ι) : ContinuousOn (W i) (Icc s t) := by unfold W; fun_prop
  have cb : ContinuousOn B (Icc s t) := by unfold B; fun_prop
  have nonneg (i : ι) (x : ℝ) : 0 ≤ W i x :=
    mul_nonneg (mul_pos (hp x) hk).le (mul_nonneg (rate i) (sq_nonneg _))
  have lim : ∀ᵐ x ∂μ, HasSum (fun i => W i x) (B x) :=
    mem.mono fun x hx => (diss x hx).mul_left _
  have summed : HasSum (fun i => ∫ x, W i x ∂μ) (∫ x, B x ∂μ) :=
    hasSum_integral_of_dominated_convergence (μ := μ) W
      (fun i => ((cw i).intervalIntegrable_of_Icc st).1.1)
      (fun i => ae_of_all μ (fun x => by rw [Real.norm_of_nonneg (nonneg i x)]))
      (lim.mono fun x hx => hx.summable)
      ((cb.intervalIntegrable_of_Icc st).1.congr (lim.mono fun x hx => hx.tsum_eq.symm)) lim
  have I (i : ι) : (∫ x in s..t, W i x) = ∫ x, W i x ∂μ := intervalIntegral.integral_of_le st
  have wlim : HasSum (fun i => ∫ x in s..t, W i x) (∫ x in s..t, B x) := by
    simp_rw [I]
    rw [intervalIntegral.integral_of_le st]
    exact summed
  have wrong : (∫ x in s..t, B x) ≤ -p s + ∫ x in s..t, B x := by
    apply le_of_tendsto wlim
    filter_upwards [eventually_ge_atTop ({j} : Finset ι)] with S hs
    have row := integrate_rows S st cont cd law (fun x hx => cost x hx S) hp dq dp
    simp only [zero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, Finset.sum_const_zero, zero_add] at row
    change (∫ x in s..t, ∑ i ∈ S, W i x) ≤
      (∑ i ∈ S, p s * ((r i - q s) * ‖z i s‖ ^ 2)) + ∫ x in s..t, B x at row
    rw [intervalIntegral.integral_finsetSum (fun i _ => (cw i).intervalIntegrable_of_Icc st)] at row
    apply row.trans
    apply add_le_add_left
    simp only [qs, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
    have hS : (∑ i ∈ S, r i * ‖z i s‖ ^ 2) ≤ D s :=
      (ds.summable.sum_le_tsum S (fun i _ => mul_nonneg (rate i) (sq_nonneg _))).trans_eq ds.tsum_eq
    have le : ‖z j s‖ ^ 2 ≤ ∑ i ∈ S, ‖z i s‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖z i s‖ ^ 2) (fun i _ => sq_nonneg _) (hs (by simp))
    have hU : U * ‖z j s‖ ^ 2 = D s + 1 := div_mul_cancel₀ _ pos.ne'
    have neg : (∑ i ∈ S, r i * ‖z i s‖ ^ 2) - U * (∑ i ∈ S, ‖z i s‖ ^ 2) ≤ -1 := by
      linarith only [hS,hU,mul_le_mul_of_nonneg_left le up.le]
    exact (mul_le_mul_of_nonneg_left neg (hp s).le).trans_eq (by ring)
  linarith only [wrong,hp s]

end
end APulso.Backward
