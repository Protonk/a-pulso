import APulso.ContactWitness

/-! The one-date test can succeed with some positive margin exactly
when the limiting rescaled centre is nonzero. -/

namespace APulso.Interference.Cosine.ComplexCoast
open Contact Real Filter Topology Set
noncomputable section

variable {c : ℤ → ℂ} {B δ : ℝ} {L : ℂ} (cap : ∀ j, ‖c j‖ ≤ B)

include cap in
theorem central_limit : ∃ L, Tendsto (scaled (path c) 0) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε pos
  have nn := (norm_nonneg _).trans (scaled_box cap 0 (le_refl 0))
  have small : Tendsto (fun s => exp (-s) * (2*ceiling B)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.mul_const (2*ceiling B)
  obtain ⟨s,hs,lt⟩ := ((eventually_ge_atTop 0).and (small.eventually_lt_const pos)).exists
  refine ⟨s,fun t st => ?_⟩
  rw [dist_eq_norm]
  apply (variation (chain cap t (hs.trans st)) (fun j _ h => scaled_box cap j h.1)
    hs le_rfl st).trans_lt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_self _ (exp_pos _).le)
    (by positivity)) lt

private theorem two_sides (lim : Tendsto (scaled (path c) 0) atTop (𝓝 L)) (A : ℝ) :
    Tendsto (fun t => ‖scaled (path c) 0 t‖^2 + A*exp (-t)) atTop (𝓝 (‖L‖^2)) := by
  simpa using (lim.norm.pow 2).add (tendsto_exp_neg_atTop_nhds_zero.const_mul A)

include cap

theorem visible_iff (lim : Tendsto (scaled (path c) 0) atTop (𝓝 L)) :
    visible c B δ ↔ δ ≤ ‖L‖^2 := by
  constructor
  · intro v
    exact ge_of_tendsto (two_sides lim (4*(ceiling B)^2)) ((eventually_ge_atTop 0).mono v)
  intro le t ht
  apply le.trans
  apply le_of_tendsto (two_sides lim (-(4*(ceiling B)^2)))
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [neg_mul,← sub_eq_add_neg]
  exact compare_power (chain cap s (ht.trans hs)) (fun j _ h => scaled_box cap j h.1)
    (right_mem_Icc.mpr (ht.trans hs)) ⟨ht,hs⟩

omit cap in
theorem late_reading (lim : Tendsto (scaled (path c) 0) atTop (𝓝 L)) (lt : δ < ‖L‖^2) (B : ℝ) :
    ∀ᶠ t in atTop, δ < ‖scaled (path c) 0 t‖^2 - 4*(ceiling B)^2*exp (-t) := by
  simpa only [neg_mul,sub_eq_add_neg] using
    (two_sides lim (-(4*(ceiling B)^2))).eventually_const_lt lt

theorem reading_iff (lim : Tendsto (scaled (path c) 0) atTop (𝓝 L)) :
    (∃ t : ℝ, 0 ≤ t ∧ 0 < ‖scaled (path c) 0 t‖^2 - 4*(ceiling B)^2*exp (-t)) ↔ L ≠ 0 := by
  constructor
  · rintro ⟨t,ht,lt⟩ zero
    have v := (visible_iff cap lim).mp (one_reading cap ht le_rfl)
    simp [zero] at v
    exact lt.not_ge (sub_nonpos.mpr v)
  intro ne
  exact ((eventually_ge_atTop 0).and (late_reading lim (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr ne)) B)).exists

end
end APulso.Interference.Cosine.ComplexCoast
