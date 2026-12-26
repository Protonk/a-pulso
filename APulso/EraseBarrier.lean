import APulso.EraseEnergy

/-! A low-mode feedback with a singular but integrable loss rate.
The moving threshold of the backward estimate grows with this rate
because the controller acts at frequency one. -/

namespace APulso.Energy
open Toromi.GlobalControl Set
noncomputable section

variable {s t K B : ℝ}

private theorem weights (s t : ℝ) (hk : 0 < K) (hb : 0 ≤ B) {U : ℝ} (up : 1 ≤ U) :
    ∃ p q : ℝ → ℝ, q s = U ∧ (∀ x, 0 < p x) ∧ Continuous p ∧ Continuous q ∧
      (∀ x, HasDerivAt p (p x * (2 * q x - K)) x) ∧
      ∀ x ∈ Ico s t, 1 ≤ q x ∧
        HasDerivAt q ((K + 2 * (B / Real.sqrt (t-x))) * q x) x := by
  let q (x : ℝ) := U * Real.exp (K * (x-s) + 4*B*(Real.sqrt (t-s) - Real.sqrt (t-x)))
  let g (x : ℝ) := 2 * q x - K
  have cq : Continuous q := by unfold q; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  let p (x : ℝ) := Real.exp (∫ y in s..x, g y)
  have dp (x : ℝ) : HasDerivAt p (p x * (2 * q x - K)) x :=
    (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable s x)
      cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).exp
  refine ⟨p,q,by simp [q],fun _ => Real.exp_pos _,
    continuous_iff_continuousAt.mpr fun x => (dp x).continuousAt,cq,dp,?_⟩
  intro x hx
  constructor
  · apply up.trans
    apply le_mul_of_one_le_right (zero_le_one.trans up)
    exact Real.one_le_exp_iff.mpr (add_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hx.1))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [hx.1])))))
  have lt := sub_pos.mpr hx.2
  have nz := (Real.sqrt_pos.mpr lt).ne'
  have d := ((((hasDerivAt_id' x).const_sub t).sqrt lt.ne').const_sub
    (Real.sqrt (t-s))).const_mul (4*B)
  apply (((((hasDerivAt_id' x).sub_const s).const_mul K).add d).exp.const_mul U).congr_deriv
  simp only [q,Pi.add_apply]
  field_simp
  ring

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem moving_row {p q : ℝ → ℝ} {z : ℝ → E} {b h : E} {x r L : ℝ}
    (pos : 0 < p x) (q1 : 1 ≤ q x) (hl : 0 ≤ L)
    (dp : HasDerivAt p (p x * (2 * q x - K)) x)
    (dq : HasDerivAt q ((K + 2*L) * q x) x)
    (law : HasDerivWithinAt z ((-r) • z x + (b + h)) (Ici x) x)
    (loss : h = 0 ∨ r = 1 ∧ -(L * ‖z x‖ ^ 2) ≤ inner ℝ (z x) h) :
    ∃ d, HasDerivWithinAt (fun y => p y * ((r - q y) * ‖z y‖ ^ 2)) d (Ici x) x ∧
      d ≤ p x * (‖b‖ ^ 2 - K * (r * ‖z x‖ ^ 2)) := by
  have active : (r - q x) * inner ℝ (z x) h ≤ q x * L * ‖z x‖ ^ 2 := by
    rcases loss with rfl | ⟨rfl,hg⟩
    · rw [inner_zero_right,mul_zero]
      exact mul_nonneg (mul_nonneg (zero_le_one.trans q1) hl) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonpos_left hg (sub_nonpos.mpr q1),
      mul_nonneg hl (sq_nonneg ‖z x‖)]
  refine ⟨_,dp.hasDerivWithinAt.mul (((dq.const_sub r).hasDerivWithinAt).mul law.norm_sq),?_⟩
  have square := sq_nonneg ‖(r - q x) • z x - b‖
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at square
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left (add_nonneg square
    (mul_nonneg (sq_nonneg (r-q x)) (sq_nonneg ‖z x‖))) pos.le,
    mul_le_mul_of_nonneg_left active pos.le]

variable {z b h : ι → ℝ → E} {r : ι → ℝ} {D : ℝ → ℝ}

/-- Even a loss of order 1/√(t−x) on the unit-frequency rows is
insufficient to collapse a nonzero state at t. -/
theorem no_merger (st : s ≤ t) (hk : 0 < K) (hb : 0 ≤ B) (rate : ∀ i, 0 ≤ r i)
    (cont : ∀ i, ContinuousOn (z i) (Icc s t)) (cd : ContinuousOn D (Icc s t))
    (diss : ∀ x ∈ Icc s t, HasSum (fun i => r i * ‖z i x‖ ^ 2) (D x))
    (law : ∀ x ∈ Ico s t, ∀ i,
      HasDerivWithinAt (z i) ((-r i) • z i x + (b i x + h i x)) (Ici x) x)
    (cost : ∀ x ∈ Ico s t, ∀ S : Finset ι, (∑ i ∈ S, ‖b i x‖ ^ 2) ≤ K * D x)
    (loss : ∀ x ∈ Ico s t, ∀ i, h i x = 0 ∨ r i = 1 ∧
      -(B / Real.sqrt (t-x) * ‖z i x‖ ^ 2) ≤ inner ℝ (z i x) (h i x))
    (fin : ∀ i, z i t = 0) : ∀ i, z i s = 0 := by
  intro j
  by_contra bad
  have ds := diss s (left_mem_Icc.mpr st)
  have nn : 0 ≤ D s := ds.nonneg (fun i => mul_nonneg (rate i) (sq_nonneg _))
  have pos := sq_pos_of_pos (norm_pos_iff.mpr bad)
  let U := (D s + 1) / ‖z j s‖ ^ 2 + 1
  have up : 1 ≤ U := le_add_of_nonneg_left (by positivity)
  obtain ⟨p,q,qs,hp,cp,cq,dp,dq⟩ := weights s t hk hb up
  obtain ⟨P,hP⟩ := isCompact_Icc.bddAbove_image (K := Icc s t) (cp.mul_const K).continuousOn
  have pp : 0 < P := (mul_pos (hp s) hk).trans_le (hP (mem_image_of_mem _ (left_mem_Icc.mpr st)))
  let δ := p s / (P * (t-s+1))
  have den := mul_pos pp (by linarith : 0 < t-s+1)
  have hd : 0 < δ := div_pos (hp s) den
  obtain ⟨S,hj,lim⟩ := truncate rate cont cd diss j hd
  let F (i : ι) (x : ℝ) := p x * ((r i - q x) * ‖z i x‖ ^ 2)
  have cf : ContinuousOn (fun x => ∑ i ∈ S, F i x) (Icc s t) := by unfold F; fun_prop
  have le := integrate_upper (g := fun _ => P * δ) st cf continuousOn_const (by
    intro x hx
    choose d der bd using fun i => moving_row (hp x) (dq x hx).1
      (div_nonneg hb (Real.sqrt_nonneg _)) (dp x) (dq x hx).2 (law x hx i) (loss x hx i)
    refine ⟨_,HasDerivWithinAt.fun_sum (u := S) (A := F) (A' := d) (fun i _ => der i),?_⟩
    apply (Finset.sum_le_sum (s := S) (fun i _ => bd i)).trans
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
    have hx' := (show x ∈ Icc s t from ⟨hx.1,hx.2.le⟩)
    apply le_trans _ (mul_le_mul_of_nonneg_right (hP (mem_image_of_mem _ hx')) hd.le)
    change _ ≤ p x * K * δ
    linarith only [mul_le_mul_of_nonneg_left (cost x hx S) (hp x).le,
      mul_le_mul_of_nonneg_left (lim x hx') (mul_pos (hp x) hk).le])
  have start : (∑ i ∈ S, F i s) ≤ -p s := by
    simp only [F,qs,← Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
    have hS : (∑ i ∈ S, r i * ‖z i s‖ ^ 2) ≤ D s :=
      (ds.summable.sum_le_tsum S (fun i _ => mul_nonneg (rate i) (sq_nonneg _))).trans_eq ds.tsum_eq
    have sing : ‖z j s‖ ^ 2 ≤ ∑ i ∈ S, ‖z i s‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖z i s‖ ^ 2) (fun i _ => sq_nonneg _) hj
    have hU : (U-1) * ‖z j s‖ ^ 2 = D s + 1 := by
      rw [show U-1 = (D s + 1) / ‖z j s‖ ^ 2 by unfold U; ring, div_mul_cancel₀ _ pos.ne']
    have neg : (∑ i ∈ S, r i * ‖z i s‖ ^ 2) - U * (∑ i ∈ S, ‖z i s‖ ^ 2) ≤ -1 := by
      linarith only [hS,hU,pos,mul_le_mul_of_nonneg_left sing (zero_le_one.trans up)]
    exact (mul_le_mul_of_nonneg_left neg (hp s).le).trans_eq (by ring)
  have stop : (∑ i ∈ S, F i t) = 0 := by simp [F,fin]
  rw [stop,intervalIntegral.integral_const,smul_eq_mul] at le
  have eq : δ * (P * (t-s+1)) = p s := div_mul_cancel₀ _ den.ne'
  linarith only [eq,le,start,mul_pos pp hd]

end
end APulso.Energy
