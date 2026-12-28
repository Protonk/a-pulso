import APulso.RecipientRate

/-! Compare the two measured drives with the change in the squared
length of the input. A nonzero coefficient pairs with the change
of each input, even when both instantaneous readings vanish. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {a : State} {k q : Lattice}

def erasureGap (u : State) (k q : Lattice) :=
  ‖inputAt u q‖ ^ 2 - ‖inputAt (omitRows (Rows.pair k) u) q‖ ^ 2

theorem gainDrive_eq (u : State) (off : q ∉ (Rows.pair k).keys) :
    let v := omitRows (Rows.pair k) u
    gainDrive u q = erasureGap u k q + ‖vectorField 1 v.val q‖ ^ 2 -
      2 * length q ^ 2 * effect u k u.val q + (inner ℂ (u.val q) (inputRate u q)).re := by
  let v := omitRows (Rows.pair k) u
  have diff : rowWork u q - rowWork v q = effect u k u.val q := by
    rw [effect_presence,outsideReceipt,if_neg off,neg_sub]
  have dg : gain v q - gain u q = -effect u k u.val q := by
    rw [rate_change _ _ off,effect_presence,neg_neg]
  have eq := congrArg₂ (· - ·) (motionWork_gain u q) (motionWork_gain v q)
  unfold motionWork at eq
  change gainDrive u q = erasureGap u k q + ‖vectorField 1 v.val q‖ ^ 2 - _ + _
  unfold gainDrive erasureGap inputAt
  linarith only [eq,congrArg (length q ^ 2 * ·) diff,congrArg (length q ^ 2 * ·) dg]

theorem helpDrive_eq (u : State) (k q : Lattice) :
    2 * helpDrive u k q = erasureGap u k q + ‖removedInput u k q‖ ^ 2 +
      2 * (inner ℂ (u.val q) (removedRate u k q)).re := by
  unfold helpDrive erasureGap removedInput
  rw [inner_sub_right,Complex.sub_re,← RCLike.re_to_complex,
    inner_self_eq_norm_sq,norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex]
  ring

theorem drive_bounds (u : State) (off : q ∉ (Rows.pair k).keys) :
    erasureGap u k q - 2 * length q ^ 2 * effect u k u.val q -
      ‖u.val q‖ * ‖inputRate u q‖ ≤ gainDrive u q ∧
    erasureGap u k q - 2 * ‖u.val q‖ * ‖removedRate u k q‖ ≤ 2 * helpDrive u k q := by
  have lower (y : CVec) : -(inner ℂ (u.val q) y).re ≤ ‖u.val q‖ * ‖y‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..))
  constructor
  · rw [gainDrive_eq u off]
    linarith only [lower (inputRate u q),
      sq_nonneg ‖vectorField 1 (omitRows (Rows.pair k) u).val q‖]
  · rw [helpDrive_eq]
    linarith only [lower (removedRate u k q),sq_nonneg ‖removedInput u k q‖]

theorem positive_after {f : ℝ → ℝ} {c : ℝ} (z : f 0 = 0)
    (d : HasDerivWithinAt f c (Ici 0) 0) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (d.mono Ioi_subset_Ici_self)
  filter_upwards [lim.eventually_const_lt hc,self_mem_nhdsWithin] with t ht hp
  rw [slope_def_field,z,sub_zero,sub_zero] at ht
  simpa only [zero_mul] using (lt_div_iff₀ (show 0 < t from hp)).mp ht

theorem opening_work (a : State) (k : Lattice) :
    Tendsto (fun t => rowWork (PeriodicIVP.flow.value a t) k) (𝓝[>] 0) (𝓝 (rowWork a k)) := by
  have h := ((work_deriv (a := a) ⟨le_rfl,PeriodicIVP.flow.positive a⟩ k).mono
    Ioi_subset_Ici_self).continuousWithinAt.tendsto
  simpa only [PeriodicIVP.flow.initial] using h

theorem direct_of_drives (off : q ∉ (Rows.pair k).keys) (gives : rowWork a k < 0)
    (g : gain a q = 0) (e : effect a k a.val q = 0)
    (grow : 0 < gainDrive a q) (help : 0 < helpDrive a k q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ (flowPrefix a).attained ∧
      let u := PeriodicIVP.flow.value a t
      0 < gain u q ∧ rowWork u k < 0 ∧ 0 < effect u k u.val q := by
  have live : 0 ∈ (flowPrefix a).attained := ⟨le_rfl,PeriodicIVP.flow.positive a⟩
  have gd := gain_deriv live q
  have ed := help_deriv live off
  simp only [PeriodicIVP.flow.initial,g,e,mul_zero,sub_zero] at gd ed
  filter_upwards [early_attained a,(opening_work a k).eventually_lt_const gives,
    positive_after (by rwa [PeriodicIVP.flow.initial]) gd grow,
    positive_after (by rwa [PeriodicIVP.flow.initial]) ed help] with t ht hk hg he
  exact ⟨ht,hg,hk,he⟩

theorem direct_at_balance (off : q ∉ (Rows.pair k).keys) (gives : rowWork a k < 0)
    (g : gain a q = 0) (e : effect a k a.val q = 0)
    (small : ‖a.val q‖ * ‖inputRate a q‖ < erasureGap a k q)
    (slow : 2 * ‖a.val q‖ * ‖removedRate a k q‖ < erasureGap a k q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ (flowPrefix a).attained ∧
      let u := PeriodicIVP.flow.value a t
      0 < gain u q ∧ rowWork u k < 0 ∧ 0 < effect u k u.val q := by
  obtain ⟨x,y⟩ := drive_bounds a off
  rw [e,mul_zero] at x
  exact direct_of_drives off gives g e (by linarith only [small,x]) (by linarith only [slow,y])

end
end APulso.Brocot
