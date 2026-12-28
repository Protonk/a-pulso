import APulso.BalancedRecipient

/-! A row can be empty at the comparison time. The work and the effect
of an erasure then vanish, but their first derivatives need not. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {a : State} {k q : Lattice}

theorem empty_work_rate (empty : a.val q = 0) :
    HasDerivWithinAt (fun t => rowWork (PeriodicIVP.flow.value a t) q)
      (‖bilinear a.val a.val q‖ ^ 2) (Ici 0) 0 := by
  have h := work_deriv (a := a) ⟨le_rfl,PeriodicIVP.flow.positive a⟩ q
  simp only [PeriodicIVP.flow.initial,gainDrive,empty,inner_zero_left,vectorField,
    PeriodicStability.laplacian,smul_zero,zero_add,gain,rowWork,norm_zero,
    Complex.zero_re,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,add_zero] at h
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
  have h := help_deriv (a := a) ⟨le_rfl,PeriodicIVP.flow.positive a⟩ off
  simp only [PeriodicIVP.flow.initial,helpDrive,removedInput,effect_eq_removed a off,
    empty,inner_zero_left,Complex.zero_re,add_zero,mul_zero,sub_zero,inner_sub_right,
    Complex.sub_re] at h
  rw [← RCLike.re_to_complex,inner_self_eq_norm_sq] at h
  exact h

/-- Compare input lengths at a vacant row only once. The conclusion
concerns the intact solution at all sufficiently small positive times. -/
theorem direct_after_erasure (empty : a.val q = 0) (off : q ∉ (Rows.pair k).keys)
    (gives : rowWork a k < 0)
    (less : let v := omitRows (Rows.pair k) a
            ‖bilinear v.val v.val q‖ < ‖bilinear a.val a.val q‖) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ (flowPrefix a).attained ∧
      let u := PeriodicIVP.flow.value a t
      0 < gain u q ∧ rowWork u k < 0 ∧ 0 < effect u k u.val q := by
  have gap : 0 < erasureGap a k q := sub_pos.mpr
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr less)
  apply direct_at_balance off gives
  · simp [gain,rowWork,empty]
  · simp [effect_eq_removed a off,empty]
  · simpa [empty] using gap
  · simpa [empty] using gap

end
end APulso.Brocot
