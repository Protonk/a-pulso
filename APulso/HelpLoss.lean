import APulso.RecipientWindow
import APulso.LastLevel

/-! A necessary condition at a loss of direct help. No shear,
initial balance or choice of scale is assumed. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set Filter Topology
open scoped InnerProductSpace
noncomputable section

theorem loss_of_help {a : State} {t T : ℝ} {q k : Lattice}
    (live : T ∈ (flowPrefix a).attained) (ht : 0 ≤ t) (lt : t < T)
    (off : q ∉ (Rows.pair k).keys)
    (helps : let u := PeriodicIVP.flow.value a t; 0 < effect u k u.val q)
    (hurts : let u := PeriodicIVP.flow.value a T; effect u k u.val q < 0) :
    ∃ s ∈ Ioo t T, let u := PeriodicIVP.flow.value a s
      effect u k u.val q = 0 ∧
      2 * (inner ℂ (u.val q) (removedRate u k q)).re ≤
        -(erasureGap u k q + ‖removedInput u k q‖^2) := by
  let u := PeriodicIVP.flow.value a
  let D := fun r => effect (u r) k (u r).val q
  change 0 < D t at helps
  change D T < 0 at hurts
  have cc : ContinuousOn D (Icc t T) :=
    (help_cont live off).mono (Icc_subset_Icc_left ht)
  obtain ⟨s,h,zero,tail⟩ := last_level lt.le cc.neg
    (neg_nonpos.mpr helps.le) (neg_nonneg.mpr hurts.le)
  have e : D s = 0 := neg_eq_zero.mp zero
  have left : t < s := h.1.lt_of_ne (fun eq => helps.ne' (eq.symm ▸ e))
  have right : s < T := h.2.lt_of_ne (fun eq => hurts.ne (eq ▸ e))
  have attained : s ∈ (flowPrefix a).attained :=
    ⟨ht.trans h.1,fun m hm => right.trans (live.2 m hm)⟩
  have d : HasDerivWithinAt D (helpDrive (u s) k q) (Ici s) s := by
    have d := help_deriv attained off
    change HasDerivWithinAt D (helpDrive (u s) k q - length q ^ 2 * D s) _ _ at d
    rwa [e,mul_zero,sub_zero] at d
  have rate : helpDrive (u s) k q ≤ 0 := by
    have lim := (hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s from lt_irrefl s)).mp
      (d.mono Ioi_subset_Ici_self)
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsGT right] with x hx
    rw [slope_def_field,e,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp (tail x (Ioo_subset_Icc_self hx)))
      (sub_nonneg.mpr hx.1.le)
  refine ⟨s,⟨left,right⟩,e,?_⟩
  change 2 * (inner ℂ ((u s).val q) (removedRate (u s) k q)).re ≤
    -(erasureGap (u s) k q + ‖removedInput (u s) k q‖^2)
  linarith only [rate,helpDrive_eq (u s) k q]

end
end APulso.Brocot
