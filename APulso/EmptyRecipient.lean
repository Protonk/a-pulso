import APulso.TripDerivative
import APulso.PairMotion

/-! A row can be empty at the comparison time. The work and the effect
of an erasure then vanish, but their first derivatives need not. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {a : State} {k q : Lattice}

private theorem empty_pairing (empty : a.val q = 0) {f : ℝ → CVec} {z : CVec}
    (d : HasDerivWithinAt f z (Ici 0) 0) :
    HasDerivWithinAt (fun t => (inner ℂ ((PeriodicIVP.flow.value a t).val q) (f t)).re)
      (inner ℂ (bilinear a.val a.val q) (f 0)).re (Ici 0) 0 := by
  have v := OpeningWeight.coefficient_right PeriodicIVP.flow a q le_rfl
    (PeriodicIVP.flow.positive a)
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 (v.inner ℂ d)
  simpa only [Function.comp_def,Complex.reCLM_apply,PeriodicIVP.flow.initial,empty,
    inner_zero_left,zero_add,vectorField,one_smul,PeriodicStability.laplacian,
    smul_zero] using h

theorem empty_work_rate (empty : a.val q = 0) :
    HasDerivWithinAt (fun t => rowWork (PeriodicIVP.flow.value a t) q)
      (‖bilinear a.val a.val q‖ ^ 2) (Ici 0) 0 := by
  have h := empty_pairing empty (Trip.nonlinear_deriv a q)
  rw [PeriodicIVP.flow.initial,← RCLike.re_to_complex,inner_self_eq_norm_sq] at h
  exact h

theorem empty_gain_rate (empty : a.val q = 0) :
    HasDerivWithinAt (fun t => gain (PeriodicIVP.flow.value a t) q)
      (‖bilinear a.val a.val q‖ ^ 2) (Ici 0) 0 := by
  have d := gain_rate a q le_rfl (PeriodicIVP.flow.positive a)
  have z : gain (PeriodicIVP.flow.value a 0) q = 0 := by
    simp [PeriodicIVP.flow.initial,gain,rowWork,empty]
  rw [z] at d
  have h := (empty_work_rate empty).sub (d.const_mul (length q ^ 2))
  simp only [mul_zero,sub_zero] at h
  exact h

/-- Erase the pair anew at each date of the intact coast. -/
theorem empty_effect_rate (empty : a.val q = 0) (off : q ∉ (Rows.pair k).keys) :
    let v := omitRows (Rows.pair k) a
    HasDerivWithinAt (fun t => let u := PeriodicIVP.flow.value a t
                               effect u k u.val q)
      (‖bilinear a.val a.val q‖ ^ 2 -
        (inner ℂ (bilinear a.val a.val q) (bilinear v.val v.val q)).re) (Ici 0) 0 := by
  let S := Rows.pair k
  let keep := fun p => p ∉ S.keys
  have mask (u : State) : Trip.retained keep u.val = (omitRows S u).val := by
    funext p
    simp [Trip.retained,keep,omitRows_apply]
  have part := empty_pairing empty (Trip.retained_deriv keep a q)
  simp only [mask,PeriodicIVP.flow.initial] at part
  have h := (empty_work_rate empty).sub part
  convert h using 1 <;> try rfl
  funext t
  simp only [Pi.sub_apply]
  rw [effect_presence,outsideReceipt,if_neg off,neg_sub]
  simp only [rowWork,omitRows_apply,off,if_false,S]

private theorem positive_after {f : ℝ → ℝ} {c : ℝ} (z : f 0 = 0)
    (d : HasDerivWithinAt f c (Ici 0) 0) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (d.mono Ioi_subset_Ici_self)
  filter_upwards [lim.eventually_const_lt hc,self_mem_nhdsWithin] with t ht hp
  rw [slope_def_field,z,sub_zero,sub_zero] at ht
  simpa only [zero_mul] using (lt_div_iff₀ (show 0 < t from hp)).mp ht

/-- Compare input lengths at a vacant row only once. The conclusion
concerns the intact solution at all sufficiently small positive times. -/
theorem direct_after_erasure (empty : a.val q = 0) (off : q ∉ (Rows.pair k).keys)
    (gives : rowWork a k < 0)
    (less : let v := omitRows (Rows.pair k) a
            ‖bilinear v.val v.val q‖ < ‖bilinear a.val a.val q‖) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ (flowPrefix a).attained ∧
      let u := PeriodicIVP.flow.value a t
      0 < gain u q ∧ rowWork u k < 0 ∧ 0 < effect u k u.val q := by
  let v := omitRows (Rows.pair k) a
  let x := bilinear a.val a.val q
  let y := bilinear v.val v.val q
  have hx : 0 < ‖x‖ := (norm_nonneg y).trans_lt less
  have e : 0 < ‖x‖ ^ 2 - (inner ℂ x y).re := by
    rw [sub_pos,sq]
    exact ((Complex.re_le_norm _).trans (norm_inner_le_norm ..)).trans_lt
      (mul_lt_mul_of_pos_left less hx)
  have g := positive_after (d := empty_gain_rate empty) (hc := pow_pos hx 2)
    (by simp [PeriodicIVP.flow.initial,gain,rowWork,empty])
  have p := positive_after (d := empty_effect_rate empty off) (hc := e)
    (by simp [PeriodicIVP.flow.initial,effect_presence,outsideReceipt,off,rowWork,
      omitRows_apply,empty])
  have d := (OpeningWeight.coefficient_right PeriodicIVP.flow a k le_rfl
    (PeriodicIVP.flow.positive a)).inner ℂ (Trip.nonlinear_deriv a k)
  have c : ContinuousWithinAt (fun t => rowWork (PeriodicIVP.flow.value a t) k) (Ioi 0) 0 :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (d.mono Ioi_subset_Ici_self).continuousWithinAt
  filter_upwards [early_attained a,g,p,c.eventually (gt_mem_nhds (by
    simpa only [PeriodicIVP.flow.initial] using gives))] with t live grow help give
  exact ⟨live,grow,give,help⟩

end
end APulso.Brocot
