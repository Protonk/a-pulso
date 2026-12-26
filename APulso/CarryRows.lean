import APulso.LossFeedback

/-! A realized controller supplies a scalar forcing history. Its heat
solution is a reference flow for the transverse rows, even when the
controller was reading the perturbed field throughout. -/

namespace APulso.Feedback
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Nine Set DrivenRows
noncomputable section

variable {u : ℝ → State} {a g : ℝ → ℝ} {s H c ε : ℝ}

/-- Solve the heat equation for a prescribed scalar command on the
attained interval. The extension of the command only serves to give a
globally differentiable representative of the reference amplitude. -/
theorem heat_reference (cg : ContinuousOn g (Icc s H)) (st : s ≤ H) (c : ℝ) :
    ∃ a : ℝ → ℝ, Continuous a ∧ a s = c ∧
      Arc (ux a) (fun x => (ux g x).val) s H ∧
      ∀ x ∈ Icc s H, HasDerivAt a (-a x + g x) x := by
  let G := IccExtend st (fun x : Icc s H => g x)
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp cg).Icc_extend'
  have same (x : ℝ) (hx : x ∈ Icc s H) : G x = g x := IccExtend_of_mem st _ hx
  let a (x : ℝ) := c * Real.exp (-(x-s)) + response 1 s x G
  let a' (x : ℝ) := -a x + G x
  have da (x : ℝ) : HasDerivAt a (a' x) x := by
    apply (((((hasDerivAt_id' x).sub_const s).neg.exp).const_mul c).add
      (response_deriv 1 s cG x)).congr_deriv
    simp only [a',a,Pi.neg_apply]
    ring
  refine ⟨a, continuous_iff_continuousAt.mpr (fun x => (da x).continuousAt),
    by simp [a,response], ?_, fun x hx => by simpa only [a',same x hx] using da x⟩
  have h := x_arc a a' da s H
  refine ⟨h.regular, ?_⟩
  intro x hx k
  have eq : (a' + a) x = g x := by
    simp only [Pi.add_apply, a', same x ⟨hx.1,hx.2.le⟩]; ring
  have law := h.equation x hx k
  simpa only [ux,eq] using law

/-- Row zero measures the correction to the heat reference. -/
theorem amplitude_change (ne : ε ≠ 0) (u : ℝ → State) (a : ℝ → ℝ) (t : ℝ) :
    amplitude (u t) = a t + 2 * ε * (change u a ε 0 t).re := by
  simp [amplitude,change,x_row,Complex.div_ofReal_re]
  field_simp
  ring

/-- The real part of the neighboring rows' contribution at row zero
reads exactly the signed test against sin x cos y. -/
theorem test_feed (ne : ε ≠ 0) (u : ℝ → State) (a : ℝ → ℝ) (s t : ℝ) :
    2 * ε * (feed (change u a ε) ε s 0 t).re = -2 * speed ε s t * test (u t) := by
  simp [feed,change,x_row,Complex.div_ofReal_im,test]
  field_simp
  ring

/-- A transverse kick changes the measured amplitude equation by the
product of the decaying horizontal shear and a signed vertical test. -/
theorem amplitude_law (hu : Arc u (fun x => (Wave.cosine xMode (g x)).val) s H)
    (cg : ContinuousOn g (Icc s H))
    (jump : u s = addKick (Wave.cosine xMode c) (kick ε)) (ne : ε ≠ 0)
    (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (fun x => amplitude (u x))
      (-amplitude (u t) + g t - 2 * speed ε s t * test (u t)) (Ici t) t := by
  obtain ⟨a,_,init,base,da⟩ := heat_reference cg (ht.1.trans ht.2.le) c
  have hz := change_system base hu (by simpa [ux,init] using jump) ne
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz.law 0 t ht)
  have len : length (key 0)^2 = 1 := by
    simp [key,length,vector,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  have diff : HasDerivWithinAt (fun x => (change u a ε 0 x).re)
      (-(change u a ε 0 t).re + (feed (change u a ε) ε s 0 t).re) (Ici t) t := by
    simpa [Function.comp_def,len,direction,Complex.real_smul] using d
  simp only [amplitude_change ne u a]
  apply ((da t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt.add (diff.const_mul (2 * ε))).congr_deriv
  rw [mul_add,test_feed ne]
  ring

theorem Evolves.command_continuous (hu : Evolves u s H) :
    ContinuousOn (fun x => controller (amplitude (u x))) (Icc s H) :=
  continuous_controller.comp_continuousOn
    ((Complex.continuous_re.comp_continuousOn (row_cont hu 0)).const_mul 2)

/-- The compensating linear term still cancels heat damping. The
indirect transport term remains in the amplitude equation. -/
theorem Evolves.amplitude_law (hu : Evolves u s H)
    (jump : u s = addKick (Wave.cosine xMode c) (kick ε)) (ne : ε ≠ 0)
    (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (fun x => amplitude (u x))
      (drift (amplitude (u t)) - 2 * speed ε s t * test (u t)) (Ici t) t := by
  apply (Feedback.amplitude_law hu hu.command_continuous jump ne t ht).congr_deriv
  simp [controller]

/-- Condition the rows on the recorded command of this realized path. -/
theorem Evolves.conditioned (hu : Evolves u s H) (st : s ≤ H)
    (jump : u s = addKick (Wave.cosine xMode c) (kick ε)) (ne : ε ≠ 0) :
    ∃ a : ℝ → ℝ, Continuous a ∧ a s = c ∧ RowSystem (change u a ε) a ε s H := by
  obtain ⟨a,ca,init,base,_⟩ := heat_reference hu.command_continuous st c
  exact ⟨a,ca,init,change_system base hu (by simpa [ux,init] using jump) ne⟩

end
end APulso.Feedback
