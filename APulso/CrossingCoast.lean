import APulso.Reversal

/-! Turn the force off exactly when the controlled amplitude reaches
zero. Even the new unforced motion immediately reverses the sign. -/

namespace APulso.Feedback
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl
open Toromi.Sobolev Toromi.PeriodicStability Nine Set Filter
open scoped Topology
noncomputable section

/-- The first measured velocity derivative is local. If the applied
force is zero at a switch, the forced and fresh right derivatives
coincide whenever both are available. -/
theorem same_rate {s H t r : ℝ} {u : ℝ → State} {f : ℝ → Coeffs}
    (hu : Arc u f s H) (ht : t ∈ Ico s H) (off : f t = 0)
    (fresh : 0 < observable (u t))
    (rate : HasDerivWithinAt (fun x => amplitude (u x)) r (Ici t) t) :
    HasDerivWithinAt (fun d => amplitude (PeriodicIVP.flow.value (u t) d)) r (Ici 0) 0 := by
  have read {a b x : ℝ} {v : ℝ → State} {g : ℝ → Coeffs}
      (hv : Arc v g a b) (hx : x ∈ Ico a b) (zero : g x = 0) :
      HasDerivWithinAt (fun y => amplitude (v y))
        (2 * ((vectorField 1 (v x).val (key 0)) 2).re) (Ici x) x := by
    have d := hv.equation x hx (key 0)
    rw [zero,Pi.zero_apply,add_zero] at d
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x
      (proj.hasFDerivAt.comp_hasDerivWithinAt x d)).const_mul 2
  rw [(uniqueDiffWithinAt_Ici t).eq_deriv (Ici t) rate (read hu ht off)]
  have live : (1:ℝ) ∈ (flowPrefix (u t)).attained :=
    (exactWeight (u t)).global_of_pos fresh 1 zero_le_one
  simpa only [PeriodicIVP.flow.initial] using
    read (Arc.of_coast live) (x := 0) ⟨le_rfl,zero_lt_one⟩ rfl

variable {s M H ε τ c : ℝ} {u v : ℝ → State}

theorem Evolves.switch_at_zero (hu : Evolves u s H)
    (jump : u s = addKick (Wave.cosine xMode c) (kick ε)) (ne : ε ≠ 0)
    (time : τ ∈ Ico s H) (fresh : 0 < observable (u τ)) (zero : amplitude (u τ) = 0) :
    (force (u τ)).val = 0 ∧
    HasDerivWithinAt (fun d => amplitude (PeriodicIVP.flow.value (u τ) d))
      (-2 * ε^2 * Real.exp (-(τ-s)) * (test (u τ) / ε)) (Ici 0) 0 := by
  have off : (force (u τ)).val = 0 := by
    simp [force,zero,controller,drift,Wave.cosine_scaled xMode 0]
  refine ⟨off,same_rate hu time off fresh ?_⟩
  apply (hu.amplitude_law jump ne τ time).congr_deriv
  rw [zero,show drift 0 = 0 by simp [drift],speed]
  field_simp
  ring

/-- At the simultaneous zero, both commands vanish. The original signs
reverse even if the controller never acts again after that clock. -/
theorem Reversal.switch (h : Reversal s M H ε u v)
    (time : τ ∈ Ioo s H) (z : ZeroCrossing u v s H τ) :
    (force (u τ)).val = 0 ∧ (force (v τ)).val = 0 ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ),
      amplitude (PeriodicIVP.flow.value (u τ) d) < 0 ∧
      0 < amplitude (PeriodicIVP.flow.value (v τ) d) := by
  obtain ⟨_,eq,fresh⟩ := h.readings τ ⟨time.1.le,time.2.le⟩
  obtain ⟨off₁,du⟩ := h.plus.switch_at_zero h.left h.nonzero ⟨time.1.le,time.2⟩ fresh z.zero.1
  obtain ⟨off₂,dv⟩ := h.minus.switch_at_zero h.right h.nonzero ⟨time.1.le,time.2⟩
    (eq ▸ fresh) z.zero.2
  obtain ⟨positive,negative⟩ := h.signal τ ⟨time.1,time.2.le⟩
  have right : (0:ℝ) ∉ Ioi (0:ℝ) := by simp
  have lu := (hasDerivWithinAt_iff_tendsto_slope' right).mp (du.mono Ioi_subset_Ici_self)
  have lv := (hasDerivWithinAt_iff_tendsto_slope' right).mp (dv.mono Ioi_subset_Ici_self)
  have coeff : -2 * ε^2 * Real.exp (-(τ-s)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero h.nonzero))
      (Real.exp_pos _)
  refine ⟨off₁,off₂,?_⟩
  filter_upwards [self_mem_nhdsWithin,lu.eventually_lt_const (mul_neg_of_neg_of_pos coeff positive),
    lv.eventually_const_lt (mul_pos_of_neg_of_neg coeff negative)] with d hd a b
  simp only [slope_def_field,PeriodicIVP.flow.initial,z.zero.1,z.zero.2,sub_zero] at a b
  rw [div_lt_iff₀ (show 0 < d from hd),zero_mul] at a
  rw [lt_div_iff₀ (show 0 < d from hd),zero_mul] at b
  exact ⟨a,b⟩

end
end APulso.Feedback
