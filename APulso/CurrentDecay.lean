import APulso.CurrentBound

/-! The longitudinal mode loses a factor exp(-t). After removing that
loss, a mean-zero wind has only a finite amount of transport left. -/

namespace APulso.Slice.Current
open Set Filter Real
noncomputable section

variable {z : ℤ → ℝ → ℂ} {f : ℤ → ℂ} {a t M : ℝ}

/-- A source of size M exp(-2s) changes a row of heat rate at least
one by at most M exp(-t), uniformly for all positive times. -/
theorem driven {v d : ℝ → ℂ} (ha : 1 ≤ a) (ht : 0 ≤ t)
    (c : ContinuousOn v (Icc 0 t))
    (law : ∀ s ∈ Ico 0 t, HasDerivWithinAt v (-(a:ℂ) * v s + d s) (Ici s) s)
    (nn : 0 ≤ M) (cap : ∀ s ∈ Ico 0 t, ‖d s‖ ≤ exp (-s) * (M * exp (-s))) :
    ‖v t - damp a t * v 0‖ ≤ M * exp (-t) := by
  let w (s : ℝ) := exp (a*(s-t))
  let B (s : ℝ) := M * exp (-t) * (1-exp (-s))
  have dw (s : ℝ) : HasDerivAt w (w s * a) s := by
    simpa [w] using (((hasDerivAt_id' s).sub_const t).const_mul a).exp
  have db (s : ℝ) : HasDerivAt B (M * exp (-t) * exp (-s)) s := by
    simpa [B] using
      ((((hasDerivAt_id' s).neg.exp).const_sub 1).const_mul (M * exp (-t)))
  have e := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => (w s:ℂ) * v s - (w 0:ℂ) * v 0)
    (f' := fun s => (w s:ℂ) * d s)
    (B := B) (B' := fun s => M * exp (-t) * exp (-s))
    (((show Continuous (fun s => (w s:ℂ)) by unfold w; fun_prop).continuousOn.mul c).sub
      continuousOn_const)
    (fun s h => ((((dw s).ofReal_comp.hasDerivWithinAt).mul (law s h)).sub_const _).congr_deriv
      (by push_cast; ring))
    (by simp [B]) (by unfold B; fun_prop) (fun s _ => (db s).hasDerivWithinAt)
    (fun s h => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by unfold w; positivity)]
      have eq : w s * exp (-s) ≤ exp (-t) := by
        rw [show w s = _ from rfl,← exp_add,exp_le_exp]
        nlinarith only [ha,h.2]
      refine (mul_le_mul_of_nonneg_left (cap s h) (by unfold w; positivity)).trans ?_
      rw [← mul_assoc]
      apply (mul_le_mul_of_nonneg_right eq (by positivity)).trans_eq
      ring)
    (right_mem_Icc.mpr ht)
  have start : (w 0 : ℂ) = damp a t := by simp [w,damp]
  rw [start,show w t = 1 by simp [w],Complex.ofReal_one,one_mul] at e
  exact e.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le))

theorem mix_decay {g : ℤ → ℂ} (hf : Rapid f) (zero : f 0 = 0) (ht : 0 ≤ t)
    (cap : ∀ j, ‖g j‖ ≤ M * exp (-t)) (j : ℤ) :
    ‖mix f g j t‖ ≤ exp (-t) * (mass f * M * exp (-t)) := by
  have sm := (mix_bound hf ht cap j).1
  have bound (p : ℤ) : ‖f p * (damp ((p:ℝ)^2) t * g (j-p))‖ ≤
      ‖f p‖ * (exp (-t) * (M * exp (-t))) := by
    by_cases h : p = 0
    · simp [h,zero]
    have ge : (1:ℝ) ≤ |(p:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |p| by have := abs_pos.mpr h; omega)
    have short : ‖damp ((p:ℝ)^2) t‖ ≤ exp (-t) := by
      rw [damp,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right
        (show (1:ℝ) ≤ (p:ℝ)^2 by nlinarith [sq_abs (p:ℝ)]) ht]
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul short (cap _) (norm_nonneg _) (exp_pos _).le) (norm_nonneg _)
  refine (norm_tsum_le_tsum_norm sm.norm).trans
    ((sm.norm.tsum_le_tsum bound (hf.mass.mul_right _)).trans_eq ?_)
  rw [tsum_mul_right,mass]
  ring

theorem heat_decay (hz : Current z f 1) (zero : f 0 = 0)
    (ht : 0 ≤ t) (nn : 0 ≤ M)
    (cap : ∀ i, ∀ s ∈ Icc 0 t, ‖z i s‖ ≤ M * exp (-s)) (j : ℤ) :
    ‖z j t - damp (1+(j:ℝ)^2) t * z j 0‖ ≤ mass f * M * exp (-t) := by
  apply driven (d := fun s => mix f (fun i => z i s) j s)
    (le_add_of_nonneg_right (sq_nonneg _)) ht ((hz.cont j).mono Icc_subset_Ici_self)
    _ (mul_nonneg (mass_nn _) nn)
  · exact fun s hs => mix_decay hz.rapid zero hs.1 (fun i => cap i s ⟨hs.1,hs.2.le⟩) _
  intro s hs
  simpa only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_intCast,mix]
    using hz.law j s hs.1

theorem free_decay (j : ℤ) (ht : 0 ≤ t) : ‖damp (1+(j:ℝ)^2) t‖ ≤ exp (-t) := by
  rw [damp,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  nlinarith [mul_nonneg (sq_nonneg (j:ℝ)) ht]

theorem decay {B : ℝ} (hz : Current z f 1) (zero : f 0 = 0)
    (small : mass f ≤ 1/2) (init : ∀ j, ‖z j 0‖ ≤ B)
    (j : ℤ) (ht : 0 ≤ t) : ‖z j t‖ ≤ 2*B * exp (-t) := by
  have bn := (norm_nonneg _).trans (init 0)
  obtain ⟨C,cn,cap⟩ := hz.cap t ht
  have improve (n : ℕ) : ∀ i, ∀ s ∈ Icc 0 t,
      ‖z i s‖ ≤ (2*B+C*exp t*(1/2)^n) * exp (-s) := by
    induction n with
    | zero =>
      intro i s hs
      rw [pow_zero,mul_one]
      apply (cap i s hs).trans
      rw [exp_neg,← div_eq_mul_inv]
      apply (le_div_iff₀ (exp_pos _)).mpr
      exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs.2) cn).trans (by linarith)
    | succ n ih =>
      intro i s hs
      have e := hz.heat_decay zero hs.1 (M := 2*B+C*exp t*(1/2)^n) (by positivity)
        (fun l x hx => ih l x ⟨hx.1,hx.2.trans hs.2⟩) i
      have b : ‖damp (1+(i:ℝ)^2) s * z i 0‖ ≤ B * exp (-s) := by
        rw [norm_mul,mul_comm B]
        exact mul_le_mul (free_decay i hs.1) (init _) (norm_nonneg _) (exp_pos _).le
      apply (norm_le_norm_sub_add _ _).trans (add_le_add e b |>.trans ?_)
      rw [← add_mul,pow_succ]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      nlinarith only [mul_le_mul_of_nonneg_right small
        (show 0 ≤ 2*B+C*exp t*(1/2)^n by positivity)]
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa using ge_of_tendsto' (((l.const_mul (C*exp t)).const_add (2*B)).mul_const (exp (-t)))
    (fun n => improve n j t (right_mem_Icc.mpr ht))

end
end APulso.Slice.Current
