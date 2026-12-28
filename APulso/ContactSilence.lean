import APulso.ContactFlat
import APulso.ComplexCoastContact
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Test at any nonnegative date, including the edge where a Taylor
series need not converge. Map the right half-plane into a disk
touching that date and use the decay from the derivative hierarchy. -/

namespace APulso.Interference.Cosine.ComplexCoast
open APulso.Slice Set Filter Topology
noncomputable section

abbrev path (c : ℤ → ℂ) (j : ℤ) (t : ℝ) := row c j t

variable {c : ℤ → ℂ} {M a : ℝ} (cap : ∀ j, ‖c j‖ ≤ M)
include cap

theorem box {T : ℝ} (j : ℤ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖path c j t‖ ≤ M * Real.exp (2*T) := by
  apply (bound cap j (show 0 ≤ (t:ℂ).re from ht.1)).trans
  rw [Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2]))
    ((norm_nonneg _).trans (cap 0))

private theorem inverse_tail (ha : 0 ≤ a) :
    LateSign.HalfPlaneTail (fun s => Contact.order (path c) 0 (a+1/(s+1))) := by
  let f := fun s : ℂ => (a:ℂ) + (s+1)⁻¹
  have re (s : ℂ) (hs : 0 ≤ s.re) : 1 ≤ (s+1).re := by simp [hs]
  have norm (s : ℂ) (hs : 0 ≤ s.re) : 1 ≤ ‖s+1‖ :=
    (re s hs).trans (Complex.re_le_norm _)
  have maps (s : ℂ) (hs : 0 ≤ s.re) : 0 < (f s).re := by
    simp only [f,Complex.add_re,Complex.ofReal_re,Complex.inv_re,Complex.normSq_eq_norm_sq]
    exact add_pos_of_nonneg_of_pos ha (div_pos (zero_lt_one.trans_le (re s hs))
      (sq_pos_of_pos (zero_lt_one.trans_le (norm s hs))))
  refine ⟨id,signal c ∘ f,fun _ _ => le_rfl,?_,?_,
    ⟨(M * Real.exp (2*(a+1)))^2,?_⟩,?_⟩
  · exact (eventually_ge_atTop (0:ℝ)).mono fun t ht => ⟨t,ht,rfl⟩
  · apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOfPred_lt_re]
    apply (signal_holo cap).differentiableOn.comp _ (fun s hs => maps s hs)
    apply DifferentiableOn.add (by fun_prop)
    apply DifferentiableOn.inv (by fun_prop)
    exact fun s hs => norm_pos_iff.mp (zero_lt_one.trans_le (norm s hs))
  · intro s hs
    have b : ‖f s‖ ≤ a+1 := by
      apply (norm_add_le _ _).trans
      rw [Complex.norm_real,Real.norm_of_nonneg ha,norm_inv]
      exact add_le_add le_rfl (inv_le_one_of_one_le₀ (norm s hs))
    apply (signal_bound cap (maps s hs).le).trans
    have nn := (norm_nonneg _).trans (cap 0)
    gcongr
  intro t _
  rw [Function.comp_apply,← signal_real]
  simp [f,one_div]

theorem analytic : AnalyticOnNhd ℝ (Contact.order (path c) 0) (Ioi 0) := by
  have h : AnalyticOnNhd ℂ (signal c) (Complex.ofReal '' Ioi 0) := by
    apply ((signal_holo cap).differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)).mono
    rintro _ ⟨t,ht,rfl⟩
    exact ht
  simpa only [signal_real,Complex.ofReal_re,path] using h.re_ofReal

/-- A zero of infinite order cannot be followed by a nonzero effect.
The date can be the launch itself. -/
theorem silence (ha : 0 ≤ a) (flat : ∀ n, Contact.order (path c) n a = 0) :
    EqOn (Contact.order (path c) 0) 0 (Ioi 0) := by
  have decay := Contact.inverse_decay ha (chain cap (a+2) (by linarith))
    (M := M * Real.exp (2*(a+1)))
    (fun j t ht => box cap j ⟨ha.trans ht.1,ht.2⟩) flat
  obtain ⟨N,bound⟩ := eventually_atTop.1 ((inverse_tail cap ha).zero_of_flat decay)
  let R := max N 1 + 1
  have hr : 0 < R := by unfold R; positivity
  have width : a < a + 1/R := lt_add_of_pos_right _ (by positivity)
  obtain ⟨t,ht,small⟩ := exists_between width
  apply (analytic cap).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
    (show t ∈ Ioi 0 from ha.trans_lt ht)
  filter_upwards [Ioo_mem_nhds ht small] with x hx
  have pos : 0 < x-a := sub_pos.mpr hx.1
  have large : R ≤ 1/(x-a) := by
    rw [le_div_iff₀ pos,mul_comm,← le_div_iff₀ hr]
    linarith [hx.2]
  have v := bound (1/(x-a)-1) (by unfold R at large; linarith [le_max_left N 1])
  simpa [sub_add_cancel,one_div,show a+(x-a)=x by ring] using v

end
end APulso.Interference.Cosine.ComplexCoast
