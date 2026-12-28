import APulso.ContactSeries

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

private def envelope (x : ℝ) := exp (2 * (1 - exp (-x)))

private theorem envelope_pos (x) : 0 < envelope x := exp_pos _

private theorem envelope_small (s : ℝ) : envelope s ≤ exp 2 :=
  exp_le_exp.mpr (by linarith [exp_pos (-s)])

private theorem envelope_rate (x) :
    HasDerivAt envelope (envelope x * (2 * exp (-x))) x := by
  apply ((((hasDerivAt_id' x).neg.exp.const_sub 1).const_mul 2).exp).congr_deriv
  unfold envelope
  simp only [Pi.neg_apply]
  ring

private theorem step (h : Chain z 1 1 2 T)
    (bound : ∀ j, ∀ t ∈ Icc 0 T, ‖scaled z j t‖ ≤ envelope t * B)
    (i : ℤ) (ht : t ∈ Icc 0 T) :
    ‖scaled z i t‖ ≤ ‖z i 0‖ + (envelope t - 1) * B := by
  let r := (i:ℝ)^2
  let p := fun x => exp (r * (x-t))
  let g := fun x => ‖z i 0‖ + (envelope x - 1) * B
  have cp : Continuous p := by unfold p; fun_prop
  have pos (x) : 0 < p x := exp_pos _
  have small (x) (hx : x ≤ t) : p x ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hx))
  have c : ContinuousOn (fun x => (p x : ℂ) * scaled z i x) (Icc 0 t) :=
    (Complex.continuous_ofReal.comp cp).continuousOn.mul
      ((scaled_cont h i).mono (Icc_subset_Icc_right ht.2))
  have d (x) (hx : x ∈ Ico 0 t) :
      HasDerivWithinAt (fun y => (p y : ℂ) * scaled z i y)
        ((p x : ℂ) * (-I * (exp (-x) : ℂ) *
          (scaled z (i-1) x + scaled z (i+1) x))) (Ici x) x := by
    have dp : HasDerivAt p (p x * r) x := by
      simpa [p] using ((((hasDerivAt_id' x).sub_const t).const_mul r).exp)
    apply (dp.ofReal_comp.hasDerivWithinAt.mul
      (scaled_rate h i ⟨hx.1,hx.2.trans_le ht.2⟩)).congr_deriv
    unfold r
    push_cast
    ring
  have g' (x) : HasDerivAt g (exp (-x) * (2*(envelope x*B))) x := by
    apply ((((envelope_rate x).sub_const 1).mul_const B).const_add ‖z i 0‖).congr_deriv
    ring
  have start : ‖(p 0 : ℂ) * scaled z i 0‖ ≤ g 0 := by
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pos _).le,
      scaled,layer_zero,g,envelope,neg_zero,exp_zero,sub_self,mul_zero,zero_mul,add_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (small 0 ht.1)
  have estimate (x) (hx : x ∈ Ico 0 t) :
      ‖(p x : ℂ) * (-I * (exp (-x) : ℂ) *
        (scaled z (i-1) x + scaled z (i+1) x))‖ ≤ exp (-x) * (2*(envelope x*B)) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pos _).le]
    have inT : x ∈ Icc 0 T := ⟨hx.1,hx.2.le.trans ht.2⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) (small x hx.2.le)).trans
      (scaled_source (bound _ _ inT) (bound _ _ inT) _)
  have endpt := image_norm_le_of_norm_deriv_right_le_deriv_boundary c d start g' estimate
    (right_mem_Icc.mpr ht.1)
  simpa [p,g] using endpt

/-- The growth factor counts the accumulated strength of the two couplings. -/
theorem scaled_envelope (h : Chain z 1 1 2 T)
    (cap : ∃ C, ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ C)
    (initial : ∀ j, ‖z j 0‖ ≤ B) (j : ℤ) (ht : t ∈ Icc 0 T) :
    ‖scaled z j t‖ ≤ exp (2 * (1 - exp (-t))) * B := by
  let S := {y | ∃ i, ∃ x ∈ Icc (0:ℝ) T, ‖scaled z i x‖ / envelope x = y}
  have ne : S.Nonempty := ⟨_,j,t,ht,rfl⟩
  have one (x) (hx : 0 ≤ x) : 1 ≤ envelope x :=
    one_le_exp_iff.mpr (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx))))
  have b (i) (x) (hx : x ∈ Icc (0:ℝ) T) : ‖scaled z i x‖ ≤ envelope x * sSup S := by
    rw [mul_comm,← div_le_iff₀ (envelope_pos _)]
    apply le_csSup _ (show ‖scaled z i x‖ / envelope x ∈ S from ⟨i,x,hx,rfl⟩)
    obtain ⟨D,d⟩ := cap
    refine ⟨exp T * D,?_⟩
    rintro _ ⟨k,y,hy,rfl⟩
    apply (div_le_self (norm_nonneg _) (one _ hy.1)).trans
    rw [scaled_eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul (exp_le_exp.mpr hy.2) (d _ _ hy) (norm_nonneg _) (exp_pos _).le
  -- An excess over B would improve the same supremum by a fixed amount.
  have all : sSup S ≤ B := by
    by_contra! more
    let d := (sSup S - B) / exp 2
    have pos : 0 < d := div_pos (sub_pos.mpr more) (exp_pos _)
    have better : sSup S ≤ sSup S - d := by
      apply csSup_le ne
      rintro _ ⟨i,x,hx,rfl⟩
      rw [div_le_iff₀ (envelope_pos _)]
      have gap : d * envelope x ≤ sSup S - B :=
        (mul_le_mul_of_nonneg_left (envelope_small x) pos.le).trans_eq (div_mul_cancel₀ _ (exp_pos _).ne')
      linarith only [gap,initial i,step h b i hx]
    linarith only [pos,better]
  exact (b _ _ ht).trans (mul_le_mul_of_nonneg_left all (envelope_pos _).le)

/-- The constant depends only on the initial uniform bound. No uniform
choice of the compact-interval bound is needed. -/
theorem scaled_bound (h : Chain z 1 1 2 T)
    (cap : ∃ C, ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ C)
    (initial : ∀ j, ‖z j 0‖ ≤ B) (j : ℤ) (ht : t ∈ Icc 0 T) :
    ‖scaled z j t‖ ≤ exp 2 * B := by
  exact (scaled_envelope h cap initial j ht).trans
    (mul_le_mul_of_nonneg_right (envelope_small t) ((norm_nonneg _).trans (initial j)))

end
end APulso.Interference.Cosine.Contact
