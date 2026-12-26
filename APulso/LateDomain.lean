import APulso.LateSign

/-! Pull a bounded complex continuation back to a half-plane. The logarithm
adds enough real time to absorb arbitrarily large imaginary times. -/

namespace APulso.LateSign
open Set Filter Real
noncomputable section

/-- The translated region in Foiaș, Hoang and Saut, §3.4, (3.5)–(3.6). -/
def timeDomain (t₀ α : ℝ) : Set ℂ :=
  {z | 0 < z.re - t₀ ∧ |z.im| < √2 * (z.re - t₀) * exp (α * (z.re - t₀))}

/-- An analytic input about the observed scalar. Agreement with the
reading is required along the real axis. -/
def ComplexTail (S : ℝ → ℝ) : Prop :=
  ∃ (t₀ α : ℝ) (F : ℂ → ℂ), 0 < t₀ ∧ 0 < α ∧
    DifferentiableOn ℂ F (timeDomain t₀ α) ∧
    (∃ C : ℝ, ∀ z ∈ timeDomain t₀ α, ‖F z‖ ≤ C) ∧
    ∀ t : ℝ, t₀ < t → F t = (S t : ℂ)

private def shift (t₀ α : ℝ) (z : ℂ) : ℂ :=
  ((t₀ + (2 + α⁻¹ * π) : ℝ) : ℂ) + z + (α⁻¹ : ℝ) * Complex.log (1 + z)

variable {α : ℝ}

private theorem shift_maps (t₀ : ℝ) (ha : 0 < α) :
    MapsTo (shift t₀ α) {z : ℂ | 0 ≤ z.re} (timeDomain t₀ α) := by
  intro z hz
  change 0 ≤ z.re at hz
  have one : 1 ≤ ‖1 + z‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simpa using hz
  have ln := log_nonneg one
  let τ := (shift t₀ α z).re - t₀
  have low : 1 + α⁻¹ * π < τ := by
    simp only [τ,shift,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.log_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    linarith [mul_nonneg (inv_pos.mpr ha).le ln]
  have pos : 0 < τ := lt_trans (by positivity) low
  have enough : ‖1 + z‖ ≤ exp (α * τ) := by
    rw [← Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one one)]
    simp only [τ,shift,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.log_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rw [show t₀ + (2 + α⁻¹ * π) + z.re + α⁻¹ * log ‖1 + z‖ - t₀ =
        (2 + α⁻¹ * π + z.re) + α⁻¹ * log ‖1 + z‖ by ring,
      mul_add,mul_inv_cancel_left₀ ha.ne']
    exact le_add_of_nonneg_left (by positivity)
  have side : |(shift t₀ α z).im| ≤ ‖1 + z‖ + α⁻¹ * π := by
    simp only [shift,Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,
      Complex.ofReal_re,Complex.log_im,zero_mul,add_zero]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (inv_pos.mpr ha)]
    exact add_le_add (by simpa using Complex.abs_im_le_norm (1 + z))
      (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (inv_pos.mpr ha).le)
  refine ⟨pos,side.trans_lt ?_⟩
  calc
    _ ≤ (1 + α⁻¹ * π) * ‖1 + z‖ := by
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) one)
    _ < τ * ‖1 + z‖ := mul_lt_mul_of_pos_right low (zero_lt_one.trans_le one)
    _ ≤ √2 * τ * exp (α * τ) := by
      gcongr
      exact le_mul_of_one_le_left pos.le (one_le_sqrt.mpr (by norm_num))

private theorem shift_diff (t₀ α : ℝ) :
    DifferentiableOn ℂ (shift t₀ α) {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  change 0 ≤ z.re at hz
  have slit : 1 + z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by simp only [Complex.add_re,Complex.one_re]; positivity))
  exact (((differentiableAt_const _).add differentiableAt_id).add
    ((differentiableAt_const _).mul
      (((differentiableAt_const _).add differentiableAt_id).clog slit))).differentiableWithinAt

/-- A direct logarithmic change of variable suffices. The map into the
complex domain need only cover a tail on the real axis. -/
theorem ComplexTail.halfPlane {S : ℝ → ℝ} (h : ComplexTail S) : HalfPlaneTail S := by
  obtain ⟨t₀,α,F,h₀,ha,hF,⟨C,hC⟩,trace⟩ := h
  let τ (t : ℝ) := t₀ + (2 + α⁻¹ * π) + t + α⁻¹ * log (1 + t)
  have delay (t : ℝ) (ht : 0 ≤ t) : t ≤ τ t ∧ t₀ < τ t := by
    have ln : 0 ≤ α⁻¹ * log (1 + t) :=
      mul_nonneg (inv_pos.mpr ha).le (log_nonneg (le_add_of_nonneg_right ht))
    have pos : 0 < 2 + α⁻¹ * π := by positivity
    unfold τ
    constructor <;> linarith
  have maps := shift_maps t₀ ha
  refine ⟨τ,F ∘ shift t₀ α,fun t ht => (delay t ht).1,?_,?_,
    ⟨C,fun z hz => hC _ (maps hz)⟩,?_⟩
  · filter_upwards [eventually_ge_atTop (τ 0)] with t ht
    have hpos := (delay 0 le_rfl).1.trans ht
    have cont : ContinuousOn τ (Icc 0 t) := by
      apply ContinuousOn.add (by fun_prop)
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro x hx
      exact (add_pos_of_pos_of_nonneg zero_lt_one hx.1).ne'
    obtain ⟨u,hu,e⟩ := intermediate_value_Icc hpos cont ⟨ht,(delay t hpos).1⟩
    exact ⟨u,hu.1,e⟩
  · apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOfPred_lt_re]
    exact hF.comp (shift_diff _ _) maps
  · intro t ht
    have e : shift t₀ α t = (τ t : ℂ) := by
      simp only [shift,τ,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_log
        (show 0 ≤ 1 + t by positivity),Complex.ofReal_one]
    rw [Function.comp_apply,e,trace _ (delay t ht).2]

end
end APulso.LateSign
