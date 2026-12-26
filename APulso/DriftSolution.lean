import APulso.DriftApprox

/-! Arbitrary continuous input to the decreasing square-root drift.
There is no Lipschitz hypothesis at zero. The uniform error estimate
for the approximate drifts passes through the scalar comparison. -/

namespace APulso.Feedback
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {s H : ℝ} {r : ℝ → ℝ}

theorem drift_continuous : Continuous drift := by unfold drift; fun_prop

private theorem drift_limit {x e : ℕ → ℝ → ℝ} {a : ℝ → ℝ}
    (cx : ∀ n, Continuous (x n)) (ca : Continuous a)
    (limit : TendstoUniformlyOn x a atTop (Icc s H))
    (err : TendstoUniformlyOn e 0 atTop (Icc s H)) (r : ℝ → ℝ) :
    TendstoUniformlyOn (fun n t => drift (x n t) + (r t + e n t))
      (fun t => drift (a t) + r t) atTop (Icc s H) := by
  let X (n : ℕ) : C(↥(Icc s H), ℝ) := ⟨_,(cx n).comp continuous_subtype_val⟩
  let A : C(↥(Icc s H), ℝ) := ⟨_,ca.comp continuous_subtype_val⟩
  let D : C(ℝ,ℝ) := ⟨drift,drift_continuous⟩
  have lim : Tendsto X atTop (𝓝 A) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp limit ε hε] with n h
    exact fun t => h t t.property
  have post := D.continuous_postcomp.tendsto A |>.comp lim
  have d := ContinuousMap.tendsto_iff_tendstoUniformly.mp post
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp d _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp err _ (half_pos hε)] with n h k
  intro t ht
  have c : dist (drift (a t)) (drift (x n t)) < ε/2 := h ⟨t,ht⟩
  have z : dist (0:ℝ) (e n t) < ε/2 := k t ht
  simp only [Real.dist_eq,abs_lt] at c z ⊢
  constructor <;> linarith

/-- The scalar subproblem with a prescribed continuous source.
Only the derivative on the requested interval is specified. -/
theorem drift_solution (st : s ≤ H) (cr : Continuous r) (c : ℝ) :
    ∃ a : ℝ → ℝ, Continuous a ∧ a s = c ∧
      ∀ t ∈ Icc s H, HasDerivAt a (drift (a t) + r t) t := by
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have pos (n) : 0 < δ n := by unfold δ; positivity
  have small : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x e cx ce start bound law using fun n => approximate_drift st cr c (pos n)
  let X (n : ℕ) : C(↥(Icc s H), ℝ) := ⟨_,(cx n).comp continuous_subtype_val⟩
  have span := sub_nonneg.mpr st
  have gap (m n : ℕ) : dist (X m) (X n) ≤ (δ m + δ n)*(H-s) := by
    apply (ContinuousMap.dist_le (mul_nonneg (add_nonneg (pos m).le (pos n).le) span)).mpr
    intro t
    rw [Real.dist_eq]
    have hp := add_nonneg (pos m).le (pos n).le
    apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 s) hp)
    apply drift_comparison hp (cx n).continuousOn (cx m).continuousOn
      ((start m).trans (start n).symm) _ t.property
    intro u hu
    have mem : u ∈ Icc s H := ⟨hu.1,hu.2.le⟩
    refine ⟨_,_,(law n u mem).hasDerivWithinAt,(law m u mem).hasDerivWithinAt,?_⟩
    rw [add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans (add_le_add (bound m u) (bound n u))
  have cauchy : CauchySeq X := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have lim : Tendsto (fun n => δ n*(H-s)) atTop (𝓝 0) := by
      simpa using small.mul_const (H-s)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    exact ⟨N,fun m hm n hn => (gap m n).trans_lt (by
      linarith only [hN m hm,hN n hn])⟩
  obtain ⟨A,lim⟩ := cauchySeq_tendsto_of_complete cauchy
  let a := IccExtend st A
  have ca : Continuous a := A.continuous.Icc_extend'
  have lt : TendstoUniformlyOn x a atTop (Icc s H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp lim) ε hε] with n h
    intro t ht
    unfold a
    rw [IccExtend_of_mem st _ ht]
    exact h ⟨t,ht⟩
  have le : TendstoUniformlyOn e 0 atTop (Icc s H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [small.eventually_lt_const hε] with n h
    intro t _
    simpa [Real.dist_eq] using (bound n t).trans_lt h
  let b t := drift (a t) + r t
  have cb : Continuous b := (drift_continuous.comp ca).add cr
  let y t := c + ∫ u in s..t, b u
  have agree : EqOn y a (Icc s H) := by
    intro t ht
    have sub : uIcc s t ⊆ Icc s H := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have int := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (μ := volume)
      (Eventually.of_forall (fun n => ((drift_continuous.comp (cx n)).add
        (cr.add (ce n))).continuousOn)) ((drift_limit cx ca lt le r).mono sub)
    apply tendsto_nhds_unique (int.const_add c)
    apply (lt.tendsto_at ht).congr
    intro n
    simp only [Pi.add_apply,Function.comp_apply]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => law n u (sub hu)) (((drift_continuous.comp (cx n)).add
        (cr.add (ce n))).intervalIntegrable s t),start]
    ring
  have dy (t) : HasDerivAt y (b t) t := by
    apply HasDerivAt.const_add
    exact intervalIntegral.integral_hasDerivAt_right (cb.intervalIntegrable s t)
      cb.stronglyMeasurable.stronglyMeasurableAtFilter cb.continuousAt
  refine ⟨y,continuous_iff_continuousAt.mpr (fun t => (dy t).continuousAt),by simp [y],?_⟩
  intro t ht
  rw [agree ht]
  exact dy t

end
end APulso.Feedback
