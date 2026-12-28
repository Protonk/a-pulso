import APulso.Release
import APulso.ReleaseContinuation
import APulso.ReleaseTest

/-! Switch off the force at a date already reached. The coast is tested
only for the time remaining to the requested horizon. -/

namespace APulso.Release
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
variable {g u : ℝ → State} {s H : ℝ}

/-- Restart the original force on elapsed time at s. Any full suffix
would attach to the prefix already observed. -/
theorem suffix_missed (hu : Arc u (fun t => (g t).val) 0 s) (hs : s ∈ Icc 0 H)
    (miss : forcedEndpoint g 0 H (u 0) = none) :
    ¬ ∃ w : ℝ → State, w 0 = PeriodicIVP.flow.value (u s) 0 ∧
      Arc w (fun x => (g (s+x)).val) 0 (H-s) := by
  rintro ⟨w,init,hw⟩
  rw [PeriodicIVP.flow.initial] at init
  have full := Slice.attach (f := fun x => g (s+x)) hu hw init.symm hs.1 hs.2
  have eq : Slice.release s g (fun x => g (s+x)) = g := by
    funext t
    rcases lt_or_ge t s with h|h
    · exact if_pos h
    · rw [Slice.release_right _ _ h,add_sub_cancel]
  rw [eq] at full
  have start : Slice.release s u w 0 = u 0 := Slice.release_left init.symm hs.1
  rw [full.endpoint (hs.1.trans hs.2) start] at miss
  contradiction

/-- A missed horizon forces a high price on any release that reaches
that horizon. The force stays on the original clock. -/
theorem missed_price (hu : Arc u (fun t => (g t).val) 0 s) (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (miss : forcedEndpoint g 0 H (u 0) = none)
    (live : H-s ∈ (flowPrefix (u s)).attained) :
    let v := PeriodicIVP.flow.value (u s)
    weight v (H-s) * (2 * exp (-1)) ≤ price v (fun x => g (s+x)) (H-s) := by
  intro v
  by_contra! small
  apply suffix_missed hu hs miss
  exact forced_of_price (Arc.of_coast live) live.1 (shift_cont cg hs) small

private theorem fourth_power {A R : ℝ}
    (bound : exp (-A/4) * (2 * exp (-1)) ≤ R) :
    exp (-A) ≤ (exp 1 / 2 * R)^4 := by
  have e : exp (-A/4) ≤ exp 1 / 2 * R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ exp 1 / 2))
    rw [show exp 1 / 2 * (exp (-A/4) * (2 * exp (-1))) =
      exp (-A/4) * (exp 1 * exp (-1)) by ring,← exp_add,add_neg_cancel,exp_zero,mul_one]
  have id : exp (-A) = exp (-A/4)^4 := by
    rw [← exp_nat_mul]
    norm_num
    ring_nf
  rw [id]
  exact pow_le_pow_left₀ (exp_pos _).le e 4

/-- No knowledge of any unforced future is required to use this
necessary condition for a miss, even at an isolated earlier date. -/
theorem quartic (hu : Arc u (fun t => (g t).val) 0 s) (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (miss : forcedEndpoint g 0 H (u 0) = none) :
    reading u H s ≤ threshold g H s := by
  unfold reading
  by_cases live : H-s ∈ (flowPrefix (u s)).attained
  · have charged := missed_price hu hs cg miss live
    have raw := price_le (Arc.of_coast live) live.1 (shift_cont cg hs)
    rw [shift_impulse] at raw
    rw [coastValue_of_live _ live,mul_one]
    exact fourth_power (charged.trans raw)
  rw [coastValue_of_dead _ live]
  exact threshold_nonneg _ _ _

/-- The action is required before H, even if the coast has a long
expensive future beyond H. -/
theorem action_by_horizon (hu : Arc u (fun t => (g t).val) 0 s) (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (miss : forcedEndpoint g 0 H (u 0) = none)
    (live : H-s ∈ (flowPrefix (u s)).attained) :
    0 < impulse g s H ∧
    4 * log (2 / (exp 1 * impulse g s H)) ≤ flowAction (u s) (H-s) := by
  have e := quartic hu hs cg miss
  rw [reading,coastValue_of_live _ live,mul_one,threshold] at e
  have pos : 0 < impulse g s H := by
    refine (impulse_nonneg g hs.2).lt_of_ne ?_
    intro eq
    rw [← eq,mul_zero,zero_pow (by decide : 4 ≠ 0)] at e
    exact (exp_pos _).not_ge e
  refine ⟨pos,?_⟩
  have le := log_le_log (exp_pos _) e
  rw [log_exp,log_pow,log_mul (by positivity) pos.ne',
    log_div (exp_pos _).ne' (by norm_num)] at le
  rw [log_div (by norm_num) (by positivity),log_mul (exp_pos _).ne' pos.ne',log_exp]
  norm_num at le
  linarith only [le]

/-- Even a force with a large fixed size bound has less and less time
to act on successive releases. -/
theorem action_of_rate (hu : Arc u (fun t => (g t).val) 0 s) (hs : s ∈ Ico 0 H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (miss : forcedEndpoint g 0 H (u 0) = none)
    (live : H-s ∈ (flowPrefix (u s)).attained)
    {K : ℝ} (pos : 0 < K) (bound : ∀ t ∈ Icc s H, minusOne (g t).val ≤ K) :
    4 * log (2 / (exp 1 * (K * (H-s)))) ≤ flowAction (u s) (H-s) := by
  obtain ⟨paid,low⟩ := action_by_horizon hu ⟨hs.1,hs.2.le⟩ cg miss live
  have cr := (mass_cont cg).mono (Icc_subset_Icc_left hs.1)
  have raw : impulse g s H ≤ K * (H-s) := by
    have est := intervalIntegral.integral_mono_on (μ := volume) hs.2.le
      (cr.intervalIntegrable_of_Icc hs.2.le) (intervalIntegrable_const (c := K)) bound
    simpa [impulse,mul_comm] using est
  have duration := sub_pos.mpr hs.2
  apply le_trans _ low
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left raw (exp_pos _).le))) (by norm_num)

/-- A full future always pays at least as much action as its initial
piece. A missing intervening coast forces a zero fresh reading. -/
theorem fresh_le (u : ℝ → State) (hs : s ≤ H) :
    observable (u s) ≤ reading u H s := by
  rw [← coastValue_observable (u s) (sub_nonneg.mpr hs),reading]
  by_cases live : H-s ∈ (flowPrefix (u s)).attained
  · rw [coastValue_of_live _ live,coastValue_of_live _ live]
    exact mul_le_mul_of_nonneg_left (G_le_one _) (exp_pos _).le
  rw [coastValue_of_dead _ live,coastValue_of_dead _ live]

/-- One successful comparison at one earlier instant characterizes
forced attainment. It tests no continuation beyond H. -/
theorem reached_iff {a : State} (hH : 0 < H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) :
    0 < forcedValue g 0 H (fun _ => 1) a ↔
      ∃ s ∈ Ico 0 H, ∃ u : ℝ → State, u 0 = a ∧ Arc u (fun t => (g t).val) 0 s ∧
        threshold g H s < reading u H s := by
  rw [forcedValue_pos_iff hH.le]
  constructor
  · rintro ⟨u,init,hu⟩
    have late := (threshold_zero cg hH).eventually_lt (reached hu cg hH) zero_lt_one
    obtain ⟨s,hs,high⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT hH)).and late).exists
    exact ⟨s,hs,u,init,hu.restrict le_rfl hs.2.le,high⟩
  rintro ⟨s,hs,u,rfl,hu,high⟩
  by_contra miss
  have none : forcedEndpoint g 0 H (u 0) = none := by
    rw [forcedEndpoint,dif_neg (fun h => miss ⟨_,h.choose_spec.2⟩)]
  exact high.not_ge (quartic hu ⟨hs.1,hs.2.le⟩ cg none)

/-- On one motion reaching every earlier date the release discounts
tend to zero at a missed horizon. No equation at H is presumed. -/
theorem missed_zero (hH : 0 < H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (earlier : ∀ s ∈ Ico 0 H, Arc u (fun t => (g t).val) 0 s)
    (miss : forcedEndpoint g 0 H (u 0) = none) :
    Tendsto (reading u H) (𝓝[<] H) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (threshold_zero cg hH)
    (Eventually.of_forall fun s => (stable_one.coast_range (H-s) (u s)).1) ?_
  filter_upwards [Ico_mem_nhdsLT hH] with s hs
  exact quartic (earlier s hs) ⟨hs.1,hs.2.le⟩ cg miss

end
end APulso.Release
