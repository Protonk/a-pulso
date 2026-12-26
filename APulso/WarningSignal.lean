import APulso.Slice

/-! A signed lower bound for the fixed low-frequency experiment. The
opening field has one occupied row at longitudinal frequency one.
All repeated transfers are included using a uniform comparison with
the diagonal heat evolution. -/

namespace APulso.Slice
open Set Toromi.GlobalControl
noncomputable section

variable {z : ℤ → ℝ → ℂ} {b c H t M : ℝ}

private def weight (j : ℤ) (t x : ℝ) := Real.exp ((1+(j:ℝ)^2)*(x-t))

private theorem weight_le (j : ℤ) {x : ℝ} (h : x ≤ t) : weight j t x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))

private theorem weighted (hz : Chain z 1 1 (2*b) H) (j : ℤ) (t x : ℝ)
    (hx : x ∈ Ico 0 H) :
    HasDerivWithinAt (fun y => weight j t y • z j y)
      (weight j t x • (factor 1 1 (2*b) x * (z (j-1) x + z (j+1) x))) (Ici x) x := by
  have dp : HasDerivAt (weight j t) (weight j t x * (1+(j:ℝ)^2)) x := by
    unfold weight
    simpa using ((((hasDerivAt_id' x).sub_const t).const_mul (1+(j:ℝ)^2)).exp)
  apply (dp.hasDerivWithinAt.smul (hz.law j x hx)).congr_deriv
  rw [one_pow, mul_one, smul_add, ← mul_smul, mul_neg, neg_smul]
  abel

private theorem unit_factor (b x : ℝ) :
    factor 1 1 (2*b) x = -Complex.I * ((b * Real.exp (-x) : ℝ) : ℂ) := by
  simp [factor]
  ring

private theorem deviation (hz : Chain z 1 1 (2*b) H) (hb : 0 < b)
    (cap : ∀ j, ∀ x ∈ Icc 0 H, ‖z j x‖ ≤ M)
    (j : ℤ) (ht : t ∈ Icc 0 H) :
    ‖z j t - weight j t 0 • z j 0‖ ≤ 2 * b * M * t := by
  have sub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have cw : Continuous (weight j t) := by unfold weight; fun_prop
  have cz : ContinuousOn (fun y => weight j t y • z j y) (Icc 0 t) :=
    cw.continuousOn.smul ((hz.cont j).mono sub)
  have cost (x : ℝ) (hx : x ∈ Ico 0 t) :
      ‖weight j t x • (factor 1 1 (2*b) x * (z (j-1) x + z (j+1) x))‖ ≤ 2 * b * M := by
    have mem := sub (show x ∈ Icc 0 t from ⟨hx.1,hx.2.le⟩)
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ weight j t x from (Real.exp_pos _).le)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (weight_le j hx.2.le)).trans
    rw [unit_factor, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have speed := mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1))
    have add := (norm_add_le _ _).trans (add_le_add (cap (j-1) x mem) (cap (j+1) x mem))
    apply (mul_le_mul speed add (norm_nonneg _) hb.le).trans
    exact le_of_eq (by ring)
  have err := norm_image_sub_le_of_norm_deriv_right_le_segment cz
    (fun x hx => weighted hz j t x ⟨hx.1,hx.2.trans_le ht.2⟩) cost t (right_mem_Icc.mpr ht.1)
  simpa only [show weight j t t = 1 by simp [weight], one_smul, sub_zero] using err

private theorem low_cap (hz : Chain z 1 1 (2*b) H)
    (bound : ∃ M : ℝ, ∀ j, ∀ t ∈ Icc 0 H, ‖z j t‖ ≤ M)
    (init : ∀ j : ℤ, z j 0 = if j = 1 then (c:ℂ) else 0)
    (hb : 0 < b) (small : b ≤ 1/64) (hc : 0 < c) (live : 0 < H) (short : H ≤ 1/4) :
    ∀ j, ∀ t ∈ Icc 0 H, ‖z j t‖ ≤ 2 * c := by
  let S := {a : ℝ | ∃ j, ∃ t ∈ Icc 0 H, ‖z j t‖ = a}
  let M := sSup S
  have cap (j : ℤ) (t : ℝ) (ht : t ∈ Icc 0 H) : ‖z j t‖ ≤ M := by
    apply le_csSup _ (show ‖z j t‖ ∈ S from ⟨j,t,ht,rfl⟩)
    obtain ⟨B,bd⟩ := bound
    refine ⟨B,?_⟩
    rintro _ ⟨i,x,hx,rfl⟩
    exact bd i x hx
  have h0 := left_mem_Icc.mpr live.le
  have pos := (norm_nonneg _).trans (cap 1 0 h0)
  have control : M ≤ c + M / 2 := by
    apply csSup_le (show S.Nonempty from ⟨_,1,0,h0,rfl⟩)
    rintro _ ⟨j,t,ht,rfl⟩
    have baseline : ‖weight j t 0 • z j 0‖ ≤ c := by
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ weight j t 0 from (Real.exp_pos _).le)]
      apply (mul_le_of_le_one_left (norm_nonneg _) (weight_le j ht.1)).trans
      rw [init]
      split <;> simp [hc.le, abs_of_pos hc]
    have d := (norm_le_norm_sub_add (z j t) (weight j t 0 • z j 0)).trans
      (add_le_add (deviation hz hb cap j ht) baseline)
    have rate : b * t ≤ 1 / 64 * (1/4) := mul_le_mul small (ht.2.trans short) ht.1 (by norm_num)
    linarith only [d, mul_le_mul_of_nonneg_right rate pos, pos]
  exact fun j t ht => (cap j t ht).trans (by linarith only [control])

private theorem neighbor_lower (hz : Chain z 1 1 (2*b) H)
    (cap : ∀ j, ∀ x ∈ Icc 0 H, ‖z j x‖ ≤ 2*c)
    (init : ∀ j : ℤ, z j 0 = if j = 1 then (c:ℂ) else 0)
    (hb : 0 < b) (small : b ≤ 1/64) (hc : 0 < c) (short : H ≤ 1/4)
    (ht : t ∈ Icc 0 H) : c / 3 ≤ (z (-1) t + z 1 t).re := by
  have low (j : ℤ) := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (deviation hz hb cap j ht))).1
  have left := low (-1)
  have right := low 1
  simp [init] at left
  rw [init, if_pos rfl, Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.ofReal_re] at right
  have rate := mul_le_mul small (ht.2.trans short) ht.1 (by norm_num : (0:ℝ) ≤ 1 / 64)
  rw [Complex.add_re]
  have loss : 1/2 ≤ weight 1 t 0 := by
    norm_num [weight]
    linarith only [Real.add_one_le_exp (-(2 * t)),ht.2,short]
  linarith only [left, right, mul_le_mul_of_nonneg_right rate hc.le,
    mul_le_mul_of_nonneg_right loss hc.le, hc]

private theorem measured_deriv (hz : Chain z 1 1 (2*b) H) (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (fun x => (weight 0 H x • z 0 x).im)
      (-(b * Real.exp (-H) * (z (-1) t + z 1 t).re)) (Ici t) t := by
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (weighted hz 0 H t ht)).congr_deriv
  change (weight 0 H t • (factor 1 1 (2*b) t * _)).im = _
  rw [unit_factor, Complex.smul_im, smul_eq_mul, zero_sub, zero_add, mul_assoc,
    neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.re_ofReal_mul]
  have e : weight 0 H t * Real.exp (-t) = Real.exp (-H) := by
    rw [weight, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [← e]
  ring

/-- The imaginary part of the central row has a fixed sign and at least
linear size throughout the first quarter unit of time. -/
theorem base_signal (hz : Chain z 1 1 (2*b) H)
    (bound : ∃ M : ℝ, ∀ j, ∀ t ∈ Icc 0 H, ‖z j t‖ ≤ M)
    (init : ∀ j : ℤ, z j 0 = if j = 1 then (c:ℂ) else 0)
    (hb : 0 < b) (small : b ≤ 1/64) (hc : 0 < c) (live : 0 < H) (short : H ≤ 1/4) :
    b * c * H / 4 ≤ -(z 0 H).im := by
  have cap := low_cap hz bound init hb small hc live short
  have decay : 3/4 ≤ Real.exp (-H) := by
    linarith only [Real.add_one_le_exp (-H),short]
  have cw : Continuous (weight 0 H) := by unfold weight; fun_prop
  have cm : ContinuousOn (fun x => (weight 0 H x • z 0 x).im) (Icc 0 H) :=
    Complex.continuous_im.comp_continuousOn (cw.continuousOn.smul (hz.cont 0))
  have est := integrate_upper (g := fun _ => -(b*c/4)) live.le cm continuousOn_const (by
    intro t ht
    refine ⟨_,measured_deriv hz ht,?_⟩
    have lower := neighbor_lower hz cap init hb small hc short (t := t) ⟨ht.1,ht.2.le⟩
    have paid := mul_le_mul (mul_le_mul_of_nonneg_left decay hb.le) lower
      (by positivity) (by positivity)
    linarith only [paid])
  rw [show weight 0 H H = 1 by simp [weight], one_smul, init, if_neg (by decide),
    smul_zero, Complex.zero_im, intervalIntegral.integral_const, smul_eq_mul] at est
  linarith only [est]

end
end APulso.Slice
