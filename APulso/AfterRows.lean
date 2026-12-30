import APulso.ContactSeries
import APulso.RowEnvelope

/-! Remove the common heat factor from the cosine chain. A bound on
each compact time interval suffices to bound all rescaled rows for
all positive time. The argument uses only the coefficient equations. -/

namespace APulso.Interference.Cosine.Contact
open APulso.Slice Set Real
open Complex (I)
noncomputable section

abbrev scaled (z : ℤ → ℝ → ℂ) := layer z 0 1

variable {z : ℤ → ℝ → ℂ} {t T B : ℝ}

theorem scaled_eq (z : ℤ → ℝ → ℂ) (i : ℤ) (t : ℝ) :
    scaled z i t = (exp t : ℂ) * z i t := by simp [scaled,layer,Chain.layer]

theorem scaled_cont (h : Chain z 1 1 2 T) (i : ℤ) :
    ContinuousOn (scaled z i) (Icc 0 T) := h.layer_cont _ _ _

theorem scaled_rate (h : Chain z 1 1 2 T) (i : ℤ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (scaled z i)
      (-((i : ℂ)^2) * scaled z i t +
        -I * (exp (-t) : ℂ) * (scaled z (i-1) t + scaled z (i+1) t)) (Ici t) t := by
  apply (h.layer_rate 0 1 i t ht).congr_deriv
  simp only [scaled,layer,Chain.layer,factor]
  norm_num [exp_neg]
  field_simp

theorem lifted_rate (h : Chain z 1 1 2 T) (i : ℤ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => (exp ((i:ℝ)^2*s) : ℂ) * scaled z i s)
      ((exp ((i:ℝ)^2*t) : ℂ) * (-I * (exp (-t) : ℂ) *
        (scaled z (i-1) t + scaled z (i+1) t))) (Ici t) t := by
  apply (((((hasDerivAt_id' t).const_mul ((i:ℝ)^2)).exp.ofReal_comp).hasDerivWithinAt).mul
    (scaled_rate h i ht)).congr_deriv
  push_cast
  ring

theorem scaled_source {a b : ℂ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (t : ℝ) :
    ‖-I * (exp (-t) : ℂ) * (a+b)‖ ≤ exp (-t) * (2*B) := by
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le,two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add ha hb)) (exp_pos _).le

/-- The growth factor counts the accumulated strength of the two couplings. -/
theorem scaled_envelope (h : Chain z 1 1 2 T)
    (cap : ∃ C, ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ C)
    (initial : ∀ j, ‖z j 0‖ ≤ B) (j : ℤ) (ht : t ∈ Icc 0 T) :
    ‖scaled z j t‖ ≤ exp (2 * (1 - exp (-t))) * B := by
  let F (i : ℤ) (x : ℝ) :=
    -I * (exp (-x) : ℂ) * (scaled z (i-1) x + scaled z (i+1) x)
  refine RowEnvelope.bound (z := scaled z) (F := F) (h := fun i => (i:ℝ)^2)
    (σ := fun x => 2 * (1 - exp (-x))) (q := fun x => 2 * exp (-x))
    (scaled_cont h) (fun _ => sq_nonneg _) ?_ ?_ (by simp) (by fun_prop) ?_ ?_ ?_ ?_ j ht
  · intro i x hx
    apply (scaled_rate h i hx).congr_deriv
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_intCast, F]
  · intro i x _ M b
    exact (scaled_source (b _) (b _) x).trans_eq (by ring)
  · intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hxy)) _) (by norm_num)
  · intro x _
    apply ((((hasDerivAt_id' x).neg.exp.const_sub 1).const_mul 2).hasDerivWithinAt).congr_deriv
    simp
  · obtain ⟨D,d⟩ := cap
    refine ⟨exp T * D,fun i x hx => ?_⟩
    rw [scaled_eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul (exp_le_exp.mpr hx.2) (d _ _ hx) (norm_nonneg _) (exp_pos _).le
  · intro i
    simpa [scaled,layer_zero] using initial i

/-- The constant depends only on the initial uniform bound. No uniform
choice of the compact-interval bound is needed. -/
theorem scaled_bound (h : Chain z 1 1 2 T)
    (cap : ∃ C, ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ C)
    (initial : ∀ j, ‖z j 0‖ ≤ B) (j : ℤ) (ht : t ∈ Icc 0 T) :
    ‖scaled z j t‖ ≤ exp 2 * B := by
  exact (scaled_envelope h cap initial j ht).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [exp_pos (-t)]))
      ((norm_nonneg _).trans (initial j)))

end
end APulso.Interference.Cosine.Contact
