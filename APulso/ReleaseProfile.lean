import APulso.ReleaseTest

/-! Discounts from different switch dates cannot have arbitrary
profiles, even on intervals shrinking to a missed horizon. -/

namespace APulso.Release
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
variable {g u : ℝ → State} {s r t H b c : ℝ}

private theorem centered {φ : State → ℝ} (stable : StableTest φ) (a : State) :
    StableTest (fun v => |φ v - φ a|) := by
  constructor
  · intro v
    obtain ⟨nv,hv⟩ := stable.range v
    obtain ⟨na,ha⟩ := stable.range a
    exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  intro v w
  apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
  rw [sub_sub_sub_cancel_right]
  exact stable.lip v w

/-- Test the distance from the later reading. Only the forced
motion to r must exist, even when we ask about coasts to t. -/
theorem product_error (hu : Arc u (fun x => (g x).val) 0 r) (hs : s ∈ Icc 0 r)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 r)) (rt : r ≤ t) :
    |reading u t s - reading u r s * reading u t r| ≤ 3 * impulse g s r := by
  have est := (hu.restrict hs.1 le_rfl).shift.coast_cost
    (g := fun x => g (s+x)) (shift_cont cg hs) (sub_nonneg.mpr hs.2)
    (centered (stable_one.coast (t-r)) (u r))
  rw [add_zero,add_sub_cancel,sub_self,abs_zero,mul_zero,zero_sub,abs_neg] at est
  have cut := coastValue_split (fun _ => 1) (u s) (sub_nonneg.mpr hs.2) (sub_nonneg.mpr rt)
  rw [show r-s+(t-r) = t-s by ring] at cut
  rw [reading,reading,reading,cut,← shift_impulse]
  by_cases live : r-s ∈ (flowPrefix (u s)).attained
  · rw [coastValue_of_live _ live,coastValue_of_live _ live,mul_one,
      ← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
    rw [coastValue_of_live _ live,abs_mul,abs_of_pos (exp_pos _),abs_abs] at est
    exact est
  rw [coastValue_of_dead _ live,coastValue_of_dead _ live,zero_mul,sub_self,abs_zero]
  rw [shift_impulse]
  exact mul_nonneg (by norm_num) (impulse_nonneg _ hs.2)

/-- The date with fraction b of the original time left. -/
def cut (H b s : ℝ) : ℝ := H - b * (H-s)

theorem cut_mem (sH : s < H) (hb : b ∈ Ioc 0 1) : cut H b s ∈ Ico s H := by
  have rem := sub_pos.mpr sH
  exact ⟨le_sub_comm.mp (mul_le_of_le_one_left rem.le hb.2),
    sub_lt_self _ (mul_pos hb.1 rem)⟩

theorem cut_mul (H s b c : ℝ) : cut H c (cut H b s) = cut H (b*c) s := by
  unfold cut
  ring

/-- A common limiting release profile at fixed fractions of the
remaining time is multiplicative. Only a left limit is used. -/
theorem profile_mul (hH : 0 < H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (earlier : ∀ s ∈ Ico 0 H, Arc u (fun x => (g x).val) 0 s)
    {f : ℝ → ℝ} (profile : ∀ a ∈ Ioc (0:ℝ) 1,
      Tendsto (fun s => reading u (cut H a s) s) (𝓝[<] H) (𝓝 (f a)))
    (hb : b ∈ Ioc 0 1) (hc : c ∈ Ioc 0 1) :
    f (b*c) = f b * f c := by
  have later : Tendsto (cut H b) (𝓝[<] H) (𝓝[<] H) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have cont : Continuous (cut H b) := by unfold cut; fun_prop
      simpa [cut] using (cont.continuousWithinAt (x := H) (s := Iio H)).tendsto
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (cut_mem hs hb).2
  have hbc : b*c ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos hb.1 hc.1,(mul_le_of_le_one_right hb.1.le hc.2).trans hb.2⟩
  have diff := ((profile (b*c) hbc).sub
    ((profile b hb).mul ((profile c hc).comp later))).abs
  have lim := (impulse_zero cg hH).const_mul 3
  rw [mul_zero] at lim
  suffices le : |f (b*c) - f b * f c| ≤ 0 from sub_eq_zero.mp (abs_nonpos_iff.mp le)
  refine le_of_tendsto_of_tendsto diff lim ?_
  filter_upwards [Ico_mem_nhdsLT hH] with s hs
  obtain ⟨sr,rH⟩ := cut_mem hs.2 hb
  have rt := (cut_mem rH hc).1
  have cost := product_error (earlier _ ⟨hs.1.trans sr,rH⟩) ⟨hs.1,sr⟩
    (cg.mono (Icc_subset_Icc_right rH.le)) rt
  rw [cut_mul] at cost
  have bound : impulse g s (cut H b s) ≤ impulse g s H := by
    have cont := mass_cont cg
    have add := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((cont.mono (Icc_subset_Icc hs.1 rH.le)).intervalIntegrable_of_Icc sr)
      ((cont.mono (Icc_subset_Icc_left (hs.1.trans sr))).intervalIntegrable_of_Icc rH.le)
    exact le_of_le_of_eq (le_add_of_nonneg_right (impulse_nonneg g rH.le)) add
  simp only [Function.comp_apply,cut_mul]
  exact cost.trans (mul_le_mul_of_nonneg_left bound (by norm_num))

end
end APulso.Release
