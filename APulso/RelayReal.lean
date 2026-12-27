import APulso.Relay

/-! A rotation of each row turns the adjacent couplings real.
Control both signs of the imaginary part uniformly over the integers. -/

namespace APulso.Relay
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Toromi.Lifetime APulso.Slice Set
open scoped ComplexConjugate
noncomputable section

private def z (k : ℤ) (t : ℝ) := Complex.I ^ k * wave k t

private theorem zcont (k : ℤ) : ContinuousOn (z k) (Icc 0 1) :=
  (wave_law.cont k).const_mul _

private def speed (k : ℤ) (t : ℝ) :=
  (-(1+(k:ℝ)^2)) • z k t + Real.exp (-t) • (z (k-1) t - z (k+1) t)

private theorem change_phase (k : ℤ) (t : ℝ) :
    Complex.I ^ k * rate wave k t = speed k t := by
  simp only [rate,speed,z,Complex.real_smul,factor,one_pow,one_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat,
    zpow_add₀ Complex.I_ne_zero,zpow_sub₀ Complex.I_ne_zero,zpow_one,
    div_eq_mul_inv,Complex.inv_I]
  ring

private theorem zrate (k : ℤ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (z k) (speed k t) t :=
  ((row_rate wave wave_law k ht).const_mul _).congr_deriv (change_phase k t)

private theorem bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℤ, ∀ t ∈ Icc (0:ℝ) 1, ‖z k t‖ ≤ L := by
  let v := Phase.datum 1 0
  refine ⟨Real.sqrt (energy v),Real.sqrt_nonneg _,fun k t ht => ?_⟩
  let u := PeriodicIVP.flow.value v t
  have live := (exactWeight _).global_of_pos (Phase.global 1 0) t ht.1
  have l := FlowEnergy.nonincrease_from v le_rfl ht.1 live.2
  rw [PeriodicIVP.flow.initial] at l
  have h : Summable (fun p => ‖u.val p‖^2) := by
    simpa [regular,profile] using lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2
  rw [z,norm_mul,norm_zpow,Complex.norm_I,one_zpow,one_mul]
  apply Real.le_sqrt (norm_nonneg _) (energy_nn _) |>.mpr
  apply le_trans _ (show energy u ≤ energy v from pow_le_pow_left₀ (Real.sqrt_nonneg _) l 2)
  rw [SlowMode.l2]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le (u.val (key 1 1 k)) 2) 2).trans (h.le_tsum _ (fun _ _ => sq_nonneg _))

private theorem improve (R : ℝ) (hr : 0 ≤ R)
    (h : ∀ k : ℤ, ∀ t ∈ Icc (0:ℝ) 1, |(z k t).im| ≤ R * Real.exp (4*t)) :
    ∀ k : ℤ, ∀ t ∈ Icc (0:ℝ) 1, |(z k t).im| ≤ R / 2 * Real.exp (4*t) := by
  intro k t ht
  let D := 1 + (k:ℝ)^2
  have dp : 0 ≤ D := by unfold D; positivity
  let F (s : ℝ) := (z k s).im * Real.exp (D*s)
  let G (s : ℝ) := R/2 * Real.exp ((4+D)*s)
  have fc : ContinuousOn F (Icc 0 1) :=
    (Complex.continuous_im.comp_continuousOn (zcont k)).mul (by fun_prop)
  have gc : Continuous G := by unfold G; fun_prop
  have compare (a : ℝ) (ha : |a| = 1) : a * F t ≤ G t := by
    let W (s : ℝ) := a * F s - G s
    have dec : AntitoneOn W (Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..) ((fc.const_mul a).sub gc.continuousOn)
      · rw [interior_Icc]
        intro s hs
        have dz := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (zrate k hs)
        exact ((((dz.mul ((hasDerivAt_id' s).const_mul D).exp).const_mul a).sub
          (((hasDerivAt_id' s).const_mul (4+D)).exp.const_mul (R/2))).differentiableAt).differentiableWithinAt
      rw [interior_Icc]
      intro s hs
      have dz := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (zrate k hs)
      have dw := ((dz.mul ((hasDerivAt_id' s).const_mul D).exp).const_mul a).sub
          (((hasDerivAt_id' s).const_mul (4+D)).exp.const_mul (R/2))
      change deriv (fun x => a * ((z k x).im * Real.exp (D*x)) - R/2 * Real.exp ((4+D)*x)) s ≤ 0
      erw [dw.deriv]
      have hs' := Ioo_subset_Icc_self hs
      have leak : a * ((z (k-1) s).im - (z (k+1) s).im) ≤ 2 * (R * Real.exp (4*s)) := by
        apply (le_abs_self _).trans
        rw [abs_mul,ha,one_mul]
        exact (abs_sub _ _).trans (by linarith [h (k-1) s hs',h (k+1) s hs'])
      have ex := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)
      have cap := (mul_le_mul_of_nonneg_left leak (Real.exp_pos (-s)).le).trans
        (mul_le_of_le_one_left (by positivity) ex)
      simp only [speed,Complex.imCLM_apply,Complex.add_im,Complex.real_smul,
        Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,Complex.sub_im,
        add_mul (4:ℝ) D s,Real.exp_add,mul_one,Function.comp_apply]
      change a * ((-D * _ + _)*_ + _ * (_ * D)) - _ ≤ _
      linarith only [mul_le_mul_of_nonneg_right cap (Real.exp_pos (D*s)).le,
        show 0 ≤ R * Real.exp (4*s) * Real.exp (D*s) * D by positivity]
    have q := dec ⟨le_rfl,zero_le_one⟩ ht ht.1
    have f0 : F 0 = 0 := by simp [F,z,opening]; split <;> simp_all
    unfold W at q
    rw [f0,mul_zero] at q
    have g0 : 0 ≤ G 0 := by unfold G; positivity
    linarith
  have both := abs_le.mpr (show -G t ≤ F t ∧ F t ≤ G t by
    constructor <;> linarith [compare 1 (by norm_num),compare (-1) (by norm_num)])
  simp only [F,G,abs_mul,abs_of_pos (Real.exp_pos _),add_mul,Real.exp_add,← mul_assoc] at both
  exact le_of_mul_le_mul_right both (Real.exp_pos _)

private theorem real_row (k : ℤ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (z k t).im = 0 := by
  obtain ⟨L,hl,h⟩ := bound
  have small (n : ℕ) : ∀ j : ℤ, ∀ s ∈ Icc (0:ℝ) 1,
      |(z j s).im| ≤ (L * (1/2:ℝ)^n) * Real.exp (4*s) := by
    induction n with
    | zero =>
      intro j s hs
      rw [pow_zero,mul_one]
      exact ((Complex.abs_im_le_norm _).trans (h j s hs)).trans
        (le_mul_of_one_le_right hl (Real.one_le_exp_iff.mpr (by linarith [hs.1])))
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact improve _ (by positivity) ih
  have l := (tendsto_const_nhds (x := L) |>.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))).mul_const
      (Real.exp (4*t))
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds l (Filter.Eventually.of_forall
    (fun n => small n k t ht))

def b (j : ℕ) (t : ℝ) : ℝ := (z j t).re

theorem b_zero : b 0 0 = 1/2 := by simp [b,z,opening]

theorem b_opening (j : ℕ) : b (j+1) 0 = 0 := by simp [b,z,opening,show (j:ℤ)+1 ≠ 0 by omega]

theorem b_cont (j : ℕ) : ContinuousOn (b j) (Icc 0 1) :=
  Complex.continuous_re.comp_continuousOn (zcont j)

theorem b_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ j : ℕ, ∀ t ∈ Icc (0:ℝ) 1, |b j t| ≤ L := by
  obtain ⟨L,hl,h⟩ := bound
  exact ⟨L,hl,fun j t ht => (Complex.abs_re_le_norm _).trans (h j t ht)⟩

theorem b_rate (j : ℕ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (b (j+1)) (-(1+((j:ℝ)+1)^2)*b (j+1) t +
      Real.exp (-t)*(b j t - b (j+1+1) t)) (Ici t) t := by
  have d := ((wave_law.law (j+1) t ht).const_mul (Complex.I ^ (j+1:ℤ)))
  simp only [one_pow,mul_one] at d
  change HasDerivWithinAt (z (j+1)) (Complex.I ^ (j+1:ℤ) * rate wave (j+1) t) (Ici t) t at d
  rw [change_phase] at d
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t d).congr_deriv
  simp only [b,speed,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,Complex.add_re,Complex.reCLM_apply,
    add_sub_cancel_right,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_natCast,Int.cast_one]

theorem flux_eq (j : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    flux wave j t = Real.exp (-t) * b j t * b (j+1) t := by
  have eq (n : ℕ) : (b n t : ℂ) = Complex.I ^ n * wave n t := by
    have a := Complex.re_add_im (z n t)
    rw [real_row n ht,Complex.ofReal_zero,zero_mul,add_zero] at a
    simpa only [b,z, zpow_natCast] using a
  have h : conj (Complex.I ^ (j+1) * wave (j+1:ℤ) t) *
      ((Real.exp (-t) : ℂ) * (Complex.I ^ j * wave j t)) =
      conj (wave (j+1:ℤ) t) * (factor 1 1 2 t * wave j t) := by
    rw [pow_succ,map_mul,map_mul,Complex.conj_I]
    have one : conj (Complex.I ^ j) * Complex.I ^ j = 1 := by
      rw [map_pow,← mul_pow,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_pow]
    simp only [factor,one_pow,one_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    linear_combination conj (wave (j+1:ℤ) t) * (Real.exp (-t):ℂ) * -Complex.I * wave j t * one
  rw [flux,← h,← eq j,← show (b (j+1) t : ℂ) = Complex.I ^ (j+1) * wave (j+1:ℤ) t by
    simpa using eq (j+1)]
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]; ring

end
end APulso.Relay
