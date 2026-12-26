import APulso.ThreadWeights
import APulso.ReturnSignal

/-! Normalize the vertical rows by their common longitudinal heat
factor, then subtract the response with no transport. Only transport
of the full rows remains as a source in the departure equation. -/

namespace APulso.Thread
open Toromi Toromi.Sobolev Nine DrivenRows Set Real Filter
noncomputable section

/-- Charge dissipation at each nonzero row. At zero, the right slope
of the norm is the norm of the source. This scalar estimate works
in an arbitrary real Hilbert space. -/
theorem norm_slope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {d : E} {t r : ℝ}
    (h : HasDerivWithinAt f ((-r) • f t + d) (Ici t) t) :
    ∃ c : ℝ, HasDerivWithinAt (fun x => ‖f x‖) c (Ici t) t ∧ c ≤ -r*‖f t‖ + ‖d‖ := by
  by_cases zero : f t = 0
  · have b : HasDerivWithinAt f d (Ioi t) t := by simpa only [zero,smul_zero,zero_add] using h.Ioi_of_Ici
    have l := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp b
    refine ⟨‖d‖,HasDerivWithinAt.Ici_of_Ioi ?_,by simp [zero]⟩
    apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mpr
    apply l.norm.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : t < x)
    simp [slope_def_module,zero,norm_smul,abs_of_pos (sub_pos.mpr hx)]
  have pos := norm_pos_iff.mpr zero
  have a := h.norm_sq.sqrt (pow_ne_zero 2 pos.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at a
  refine ⟨_,a,?_⟩
  rw [div_le_iff₀ (by positivity),inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hle : inner ℝ (f t) d ≤ ‖f t‖ * ‖d‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (f t) d)
  linarith only [hle]

def raw (z : ℤ → ℝ → ℂ) (m : ℤ) (t : ℝ) :=
  ‖departure z a m t‖ + response 1 (1/2) t a * ‖direction m‖

theorem response_nn (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) : 0 ≤ response 1 (1/2) t a :=
  intervalIntegral.integral_nonneg ht.1 (fun x hx =>
    mul_nonneg (exp_pos _).le (a_nonneg x ⟨hx.1,hx.2.trans ht.2⟩))

variable {z : ℤ → ℝ → ℂ}

theorem departure_cont (hz : RowSystem z a 4 (1/2) 1) (m : ℤ) :
    ContinuousOn (departure z a m) (Icc (1/2) 1) :=
  (ContinuousOn.smul (show ContinuousOn (fun t : ℝ => 4*exp (t-1/2))
      (Icc (1/2) 1) by fun_prop) (hz.cont m)).sub
    ((response_continuous 1 (1/2) a_cont).continuousOn.smul (continuousOn_const (c := direction m)))

theorem raw_cont (hz : RowSystem z a 4 (1/2) 1) (m : ℤ) :
    ContinuousOn (raw z m) (Icc (1/2) 1) :=
  (departure_cont hz m).norm.add ((response_continuous _ _ a_cont).continuousOn.mul_const _)

theorem raw_nn (_hz : RowSystem z a 4 (1/2) 1) (m : ℤ) (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) :
    0 ≤ raw z m t := add_nonneg (norm_nonneg _) (mul_nonneg (response_nn t ht) (norm_nonneg _))

private theorem full_le (m : ℤ) (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) :
    ‖(4*exp (t-1/2)) • z m t‖ ≤ raw z m t := by
  have b := norm_add_le (departure z a m t) (response 1 (1/2) t a • direction m)
  rw [norm_smul,Real.norm_of_nonneg (response_nn t ht)] at b
  exact le_trans (le_of_eq (by rw [departure,sub_add_cancel])) b

theorem raw_bound (hz : RowSystem z a 4 (1/2) 1) :
    ∃ M : ℝ, ∀ m, ∀ t ∈ Icc (1/2:ℝ) 1, raw z m t ≤ M := by
  obtain ⟨N,cap⟩ := hz.bounded
  obtain ⟨L,bound⟩ := isCompact_Icc.bddAbove_image
    ((response_continuous 1 (1/2) a_cont).continuousOn (s := Icc (1/2) 1))
  refine ⟨4*exp 1*N + L + L,fun m t ht => ?_⟩
  have b : response 1 (1/2) t a * ‖direction m‖ ≤ L :=
    (mul_le_of_le_one_right (response_nn _ ht)
      (by unfold direction; split <;> simp)).trans (bound (mem_image_of_mem _ ht))
  apply add_le_add _ b
  unfold departure
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_smul,
    Real.norm_of_nonneg (response_nn _ ht)]
  apply add_le_add _ b
  have nn : 0 ≤ N := (norm_nonneg _).trans (cap m t ht)
  gcongr
  · linarith [ht.2]
  · exact cap _ _ ht

private theorem law (hz : RowSystem z a 4 (1/2) 1)
    (m : ℤ) (t : ℝ) (ht : t ∈ Ico (1/2:ℝ) 1) :
    HasDerivWithinAt (departure z a m)
      ((-(m:ℝ)^2) • departure z a m t + (4*exp (t-1/2)) • feed z 4 (1/2) m t) (Ici t) t := by
  have step : HasDerivAt (fun x => 4*exp (x-1/2)) (4*exp (t-1/2)) t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const (1/2)).exp).const_mul 4)
  have response_step := (response_deriv 1 (1/2) a_cont t).smul_const (direction m)
  have rate : length (key m)^2 = 1 + (m:ℝ)^2 := by
    simp [key,length,vector,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  have normed : 4 * exp (t-1/2) * input a (1/2) t = a t := by
    rw [input, Real.exp_neg]
    field_simp
  have dir : ((m:ℝ)^2) • direction m = direction m := by
    by_cases h : m = 1 ∨ m = -1
    · rcases h with rfl|rfl <;> norm_num
    · simp [direction,h]
  apply ((step.hasDerivWithinAt.smul (hz.law m t ht)).sub
    response_step.hasDerivWithinAt).congr_deriv
  rw [rate,smul_add,smul_add,← mul_smul _ (input a (1/2) t),normed]
  simp only [departure,smul_add,neg_smul,add_smul,one_smul,neg_mul,one_mul,
    smul_neg,sub_eq_add_neg]
  rw [smul_comm ((m:ℝ)^2) (response _ _ _ _), dir, smul_comm ((m:ℝ)^2) (4 * exp _)]
  abel

theorem departure_law (hz : RowSystem z a 4 (1/2) 1)
    (m : ℤ) (t : ℝ) (ht : t ∈ Ico (1/2:ℝ) 1) :
    ∃ c : ℝ, HasDerivWithinAt (fun x => ‖departure z a m x‖) c (Ici t) t ∧
      c ≤ -(m:ℝ)^2 * ‖departure z a m t‖ +
        2*exp (-(t-1/2)) * (raw z (m-1) t + raw z (m+1) t) := by
  obtain ⟨c,hc,cap⟩ := norm_slope (law hz m t ht)
  refine ⟨c,hc,cap.trans (add_le_add le_rfl ?_)⟩
  have ht' : t ∈ Icc (1/2:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  have bound := add_le_add (full_le (z := z) (m-1) t ht') (full_le (z := z) (m+1) t ht')
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (by positivity))
  simp only [feed,speed,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 4 * exp (t-1/2)),
    norm_mul,norm_neg,Complex.norm_I,one_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 4 * exp (-(t-1/2)))]
  have h := norm_add_le (z (m-1) t) (z (m+1) t)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by positivity)) (by positivity))
  exact le_of_eq (by ring)

end
end APulso.Thread
