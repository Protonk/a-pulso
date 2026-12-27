import APulso.RowRevival

/-! Action spent forming the second row and its release reading. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set MeasureTheory Real
noncomputable section

variable {a g : ℝ → ℝ} {s H ε : ℝ} {v : ℝ → State}

private theorem speed_mass (hv : Transverse a g s H ε v) (t : ℝ) (ht : t ∈ Icc s H) :
    |speed ε s t| ≤ wiener (v t).val := by
  have h := wiener_le_of_vertical (kick_flat _) (vertical_replay hv.path hv.jump t ht)
  simpa only [kick, Wave.cosine_wiener, hNorm, mul_one, one_mul] using h

private def total (v : ℝ → State) (i : ℤ) (t : ℝ) := row (v t) i

private theorem off_law (hv : Transverse a g s H ε v) (m : ℤ) (ne : m ≠ 0)
    (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (total v m)
      ((-(length (key m))^2) • total v m t + feed (total v) ε s m t) (Ici t) t := by
  have vert := vertical_replay hv.path hv.jump t ⟨ht.1,ht.2.le⟩
  have adv := vert.nonlinear_eq (kick_plane (speed ε s t))
  rw [carrier, kick, Wave.cosine_bilinear, sub_zero] at adv
  have tr := transport (speed ε s t) ((v t).val - (carrier ε s t).val) m
  simp only [Pi.sub_apply, PiLp.sub_apply, carrier, kick_flat, sub_zero] at tr
  unfold kick at tr
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
  apply (read.hasFDerivAt.comp_hasDerivWithinAt t (hv.path.equation t ht (key m))).congr_deriv
  change vectorField 1 (v t).val (key m) 2 + row (ux g t) m = _
  rw [x_row,if_neg ne,add_zero,vectorField,adv]
  simp [one_smul, PeriodicStability.laplacian, tr, total, row, feed]

private theorem heat_estimate (hv : Transverse a g s H ε v) (m : ℤ) (ne : m ≠ 0)
    {t C : ℝ} {b : ℝ → ℝ} (ht : t ∈ Icc s H) (hc : 0 ≤ C)
    (cb : ContinuousOn b (Icc s H))
    (bound : ∀ x ∈ Icc s t, C * ‖feed (total v) ε s m x‖ ≤ b x) :
    C * ‖row (v t) m‖ ≤ ∫ x in s..t, b x := by
  let r := length (key m)^2
  let p x := exp (r * (x-t))
  have cp : Continuous p := by unfold p; fun_prop
  have dp (x : ℝ) : HasDerivAt p (p x * r) x := by
    simpa [p] using ((((hasDerivAt_id' x).sub_const t).const_mul r).exp)
  have sub : Icc s t ⊆ Icc s H := Icc_subset_Icc_right ht.2
  have der (x : ℝ) (hx : x ∈ Ioo s t) :
      HasDerivWithinAt (fun y => p y • total v m y)
        (p x • feed (total v) ε s m x) (Ioi x) x := by
    have d := (dp x).hasDerivWithinAt.smul
      ((off_law hv m ne x ⟨hx.1.le,hx.2.trans_le ht.2⟩).mono Ioi_subset_Ici_self)
    convert! d using 1
    rw [smul_add, ← mul_smul, mul_neg, neg_smul]
    unfold r
    abel
  have c (i : ℤ) : ContinuousOn (total v i) (Icc s t) := (row_cont hv.path i).mono sub
  have cf : ContinuousOn (feed (total v) ε s m) (Icc s t) := by
    unfold feed speed
    exact ContinuousOn.mul (by fun_prop) ((c _).add (c _))
  have ci : IntervalIntegrable (fun x => p x • feed (total v) ε s m x) volume s t := (cp.continuousOn.smul cf).intervalIntegrable_of_Icc ht.1
  have sol := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (cp.continuousOn.smul (c m)) der ci
  have init : total v m s = 0 := by
    simp only [total,hv.jump,row,addKick,Pi.add_apply,PiLp.add_apply,kick_flat,add_zero]
    exact (x_row a s m).trans (if_neg ne)
  change (∫ x in s..t, p x • feed (total v) ε s m x) = p t • total v m t - p s • total v m s at sol
  simp only [init,smul_zero,sub_zero,show p t = 1 by simp [p],one_smul] at sol
  change C * ‖total v m t‖ ≤ _
  rw [← sol]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1) hc).trans
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht.1 (ci.norm.const_mul _) ((cb.mono sub).intervalIntegrable_of_Icc ht.1)
  intro x hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < p x from exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (sub_nonpos.mpr hx.2)))) hc).trans (bound x hx)

private theorem feed_cost {m : ℤ} {t M : ℝ}
    (l : ‖row (v t) (m-1)‖ ≤ M) (r : ‖row (v t) (m+1)‖ ≤ M) :
    ‖feed (total v) ε s m t‖ ≤ |speed ε s t| * M := by
  simp only [feed, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  have nb := (norm_add_le _ _).trans (add_le_add l r)
  exact (mul_le_mul_of_nonneg_left nb (by positivity : 0 ≤ |speed ε s t| / 2)).trans_eq (by ring)

/-- The carrier is part of the replay mass. The first transfer costs at
most the action to date, and the next transfer pays a second such factor
when measured at the terminal carrier speed. -/
theorem row_action (hv : Transverse a g s H ε v) (st : s ≤ H) :
    let A := ∫ t in s..H, wiener (v t).val ^ 2
    |(row (v H) 2).re| ≤ |ε| * (H-s) * A ∧
    |ε|^2 * Real.exp (-2*(H-s)) * (H-s) ≤ A ∧
    |ε * Real.exp (-(H-s)) / 2 * (row (v H) 2).re| ≤ A^2 / 2 := by
  let W t := wiener (v t).val
  let A := ∫ t in s..H, W t ^ 2
  have cw : ContinuousOn W (Icc s H) :=
    (path_masses hv.path.regular (fun t _ => (v t).property.1.1) (fun _ _ _ => rfl)).2.1
  have cs := cw.pow 2
  have floor (t : ℝ) (ht : t ∈ Icc s H) :
      |speed ε s H| ≤ |speed ε s t| := by
    simp only [speed, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [ht.2])) (abs_nonneg _)
  have lower : |speed ε s H|^2 * (H-s) ≤ A := by
    rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on st intervalIntegrable_const (cs.intervalIntegrable_of_Icc st)
    intro t ht
    exact pow_le_pow_left₀ (abs_nonneg _) ((floor t ht).trans (speed_mass hv t ht)) 2
  have ha : 0 ≤ A := (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr st)).trans lower
  have first (m : ℤ) (ne : m ≠ 0) (t : ℝ) (ht : t ∈ Icc s H) : ‖row (v t) m‖ ≤ A := by
    rw [← one_mul ‖_‖]
    apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun x => sq_nonneg (W x)) (cs.intervalIntegrable_of_Icc st))
    apply heat_estimate hv m ne ht zero_le_one cs
    intro x hx
    rw [one_mul, sq]
    have h := speed_mass hv x ⟨hx.1,hx.2.trans ht.2⟩
    exact (feed_cost (row_le _ _) (row_le _ _)).trans
      (mul_le_mul_of_nonneg_right h ((abs_nonneg _).trans h))
  have cost (t : ℝ) (ht : t ∈ Icc s H) :
      ‖feed (total v) ε s 2 t‖ ≤ |speed ε s t| * A :=
    feed_cost (first (2-1) (by decide) t ht) (first (2+1) (by decide) t ht)
  have read := Complex.abs_re_le_norm (row (v H) 2)
  refine ⟨read.trans ?_, ?_, ?_⟩
  · have b := heat_estimate hv 2 (by decide) (right_mem_Icc.mpr st) zero_le_one
      (continuousOn_const (c := |ε| * A)) (by
        intro t ht
        rw [one_mul]
        apply (cost t ht).trans
        rw [speed,abs_mul,abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
          (exp_le_one_iff.mpr (by linarith [ht.1]))) ha)
    rw [one_mul,intervalIntegral.integral_const,smul_eq_mul] at b
    exact b.trans_eq (by ring)
  · rw [speed,abs_mul,abs_of_pos (exp_pos _),mul_pow,← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * -(H-s) = -2*(H-s) by ring] at lower
    exact lower
  · have b := heat_estimate hv 2 (by decide) (right_mem_Icc.mpr st) (abs_nonneg (speed ε s H))
      (cs.mul_const A) (by
        intro t ht
        apply (mul_le_mul_of_nonneg_left (cost t ht) (abs_nonneg _)).trans
        rw [← mul_assoc,sq]
        have h := speed_mass hv t ht
        exact mul_le_mul_of_nonneg_right (mul_le_mul ((floor t ht).trans h) h
          (abs_nonneg _) ((abs_nonneg _).trans h)) ha)
    rw [intervalIntegral.integral_mul_const] at b
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div,sq]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left read (abs_nonneg _)).trans b) (by norm_num)

/-- A bound on the stored row itself, with the kick eliminated. -/
theorem formation_cost (hv : Transverse a g s H ε v) (st : s ≤ H) :
    (row (v H) 2).re ^ 2 * Real.exp (-2*(H-s)) ≤
      (H-s) * (∫ t in s..H, wiener (v t).val ^ 2)^3 := by
  let A := ∫ t in s..H, wiener (v t).val ^ 2
  obtain ⟨first,second,_⟩ := row_action hv st
  have sq := pow_le_pow_left₀ (abs_nonneg _) first 2
  rw [sq_abs] at sq
  have nn := sub_nonneg.mpr st
  calc
    _ ≤ (|ε| * (H-s) * A)^2 * exp (-2*(H-s)) :=
      mul_le_mul_of_nonneg_right sq (exp_pos _).le
    _ = (|ε|^2 * exp (-2*(H-s)) * (H-s)) * ((H-s)*A^2) := by ring
    _ ≤ A * ((H-s)*A^2) := mul_le_mul_of_nonneg_right second (by positivity)
    _ = (H-s) * A^3 := by ring

/-- Necessary replay action for a measured signed slope. The observation
is made on the unforced continuation of the attained velocity. -/
theorem slope_cost (hv : Transverse a g s H ε v)
    (base : Arc (ux a) (fun t => (ux g t).val) s H)
    (st : s < H) (ne : ε ≠ 0) (small : |ε| * (H-s) < 1)
    (center : row (v H) 0 = 0) (quiet : test (v H) = 0) (pos : 0 < observable (v H))
    {D : ℝ} (rate : HasDerivWithinAt (fun t => test (PeriodicIVP.flow.value (v H) t))
      D (Ici 0) 0) :
    √(2 * |D|) ≤ ∫ t in s..H, wiener (v t).val ^ 2 := by
  rw [(uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ rate
    (row_rate hv base st ne small center quiet pos)]
  exact (Real.sqrt_le_iff.mpr ⟨intervalIntegral.integral_nonneg st.le fun _ _ => sq_nonneg _,
    by linarith only [(row_action hv st.le).2.2]⟩)

end
end APulso.Nine
