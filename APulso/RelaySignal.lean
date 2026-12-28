import APulso.RelayComparison

/-! The real component of the horizontal row is read from the same
coast. It determines the opening sign even without access to the seed. -/

namespace APulso.Crosswind.Relay
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex Set Filter APulso.FourierFlip
open scoped Topology
noncomputable section
variable (α b : ℂ)

/-- The cosine coefficient, in the Fourier normalization used throughout. -/
def signal (α b : ℂ) (t : ℝ) :=
  ((PeriodicIVP.flow.value (launch α b) t).val mode.k 1).re

theorem absent : signal α b 0 = 0 := by simp [signal,PeriodicIVP.flow.initial,vacant]

theorem signal_rate :
    HasDerivWithinAt (signal α b) (4*b.im) (Ici 0) 0 := by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 (created α b).2).congr_deriv
  norm_num [Complex.mul_re,Complex.mul_im]

theorem silent_signal (hb : b.im = 0) {t : ℝ} (ht : 0 ≤ t) : signal α b t = 0 := by
  have sym : Fixed 2 2 (launch 0 b) := by
    simpa [show (b.re : ℂ) = b from Complex.ext (by simp) (by simp [hb])] using
      (symmetries 0 b.re).1
  have eq := FourierFlip.coast 2 2 sym ht ((family b).live 0 ht).2
  have e := congrArg (fun v : CVec => (v 1).re) (eq mode.k)
  have same : (PeriodicIVP.flow.value (launch α b) t).val mode.k 1 =
      (PeriodicIVP.flow.value (launch 0 b) t).val mode.k 1 :=
    sub_eq_zero.mp (((family b).vertical α ht).second _)
  rw [signal,same]
  norm_num [phase,mode,conjVec,I_sq] at e ⊢
  linarith

theorem signal_sign (hb : b.im ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < b.im * signal α b t := by
  have d := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (((signal_rate α b).mono Ioi_subset_Ici_self).const_mul b.im)
  have pos : 0 < b.im * (4*b.im) := by nlinarith [sq_pos_of_ne_zero hb]
  filter_upwards [d.eventually (lt_mem_nhds pos), self_mem_nhdsWithin] with t ht h
  rw [slope_def_field,absent,mul_zero,sub_zero,sub_zero] at ht
  exact (div_pos_iff_of_pos_right (mem_Ioi.mp h)).mp ht

variable (r s : ℝ)

theorem visible_sign (hb : b.im ≠ 0) (hrs : r ≠ s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (r-s) * signal α b t * difference b r s t < 0 := by
  filter_upwards [signal_sign α b hb,separates b r s hb hrs] with t h d
  apply neg_of_mul_neg_right _ (sq_nonneg b.im)
  nlinarith only [mul_pos h d]

theorem same_privacy (hrs : r ≠ s) :
    (∀ t : ℝ, 0 ≤ t → difference b r s t = 0) ↔
    (∀ t : ℝ, 0 ≤ t → signal α b t = 0) := by
  rw [private_iff b r s hrs]
  refine ⟨fun hb t ht => silent_signal α b hb ht,fun quiet => by_contra fun hb => ?_⟩
  obtain ⟨t,ht,pos⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (signal_sign α b hb)).exists
  simp [quiet t (le_of_lt ht)] at pos

/-- With a nonzero real seed the new horizontal row is present
and every label registers the same strictly negative change. -/
theorem active_hidden (hb : b.im = 0) (ne : b ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (PeriodicIVP.flow.value (launch α b) t).val mode.k 1 ≠ 0 ∧
      marked (launch 1 b) t < 0 ∧
      ∀ x : ℝ, marked (launch (1+x*I) b) t - marked (launch (x*I) b) t =
        marked (launch 1 b) t := by
  have a := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    ((created α b).2.mono Ioi_subset_Ici_self)
  have d := marked_right (launch 1 b) le_rfl (PeriodicIVP.flow.positive (launch 1 b))
  rw [initial_rate,norm_one,one_pow] at d
  have rate := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (d.mono Ioi_subset_Ici_self)
  have nz : -4 * I * b ≠ 0 := by simp [ne]
  filter_upwards [a.eventually_ne nz,rate.eventually (gt_mem_nhds neg_one_lt_zero),
    self_mem_nhdsWithin] with t present neg ht
  have pos := mem_Ioi.mp ht
  refine ⟨fun e => ?_,?_,fun x => by rw [split b x hb pos.le,add_sub_cancel_right]⟩
  · simp [slope_def_module,PeriodicIVP.flow.initial,vacant,e] at present
  · rw [slope_def_field,initial_value,sub_zero,sub_zero] at neg
    simpa only [zero_mul] using (div_lt_iff₀ pos).mp neg

end
end APulso.Crosswind.Relay
