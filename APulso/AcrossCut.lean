import APulso.AtTime
import APulso.Mixed
import APulso.ReceiptCoast
import APulso.Restart
import APulso.Shear

/-! A fast shear can spend an extra discount just after the cut.
Every fixed finite list of numerical questions sees the same limit
as if that discount had already been spent. The payoff at a missing
endpoint is extended by zero. An attainment flag is a separate test. -/

namespace APulso.Shear
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

private theorem overlap_cost (u : State) (a : ℝ) {h : ℝ}
    (live : h ∈ (flowPrefix u).attained) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ hn : 0 < n,
      (∫ s in 0..h, Mixed.rate u (wave hn a) s) ≤ C / n := by
  have mass := (path_masses (PeriodicIVP.flow.continuous3 u h live.1 live.2)
    (fun s _ => (PeriodicIVP.flow.value u s).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨M, bound⟩ := isCompact_Icc.bddAbove_image mass
  have pos : 0 ≤ M := (show 0 ≤ wiener (PeriodicIVP.flow.value u 0).val from
    tsum_nonneg fun _ => norm_nonneg _).trans (bound (mem_image_of_mem _ (left_mem_Icc.mpr live.1)))
  refine ⟨M * |a|, fun n hn => ?_⟩
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have cmp : (∫ s in 0..h, Mixed.rate u (wave hn a) s) ≤
      ∫ s in 0..h, (M * |a| * n) * exp (-(n:ℝ)^2 * s) := by
    apply intervalIntegral.integral_mono_on live.1
      ((Mixed.forced u _ live (wave_live hn a live.1)).continuous_price.intervalIntegrable_of_Icc live.1)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro s hs
    unfold Mixed.rate
    rw [wave_flow hn a hs.1, (wave_ray hn _).mass, abs_mul, abs_of_pos (exp_pos _)]
    calc
      _ ≤ M * ((n:ℝ) * (exp (-(n:ℝ)^2 * s) * |a|)) :=
        mul_le_mul_of_nonneg_right (bound (mem_image_of_mem _ hs)) (by positivity)
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp
    (neg_ne_zero.mpr (pow_ne_zero 2 np.ne')), integral_exp, mul_zero, exp_zero, smul_eq_mul] at cmp
  apply cmp.trans
  calc
    _ = M * |a| / n * (1 - exp (-(n:ℝ)^2 * h)) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le)

private theorem after_wait (u : State) (a : ℝ) (cs : List Instruction) {h : ℝ}
    (pos : 0 < h) (live : h ∈ (flowPrefix u).attained) :
    Tendsto (fun n : ℕ => payoff (.coast h :: cs) (addKick u (wave (Nat.succ_pos n) a)))
      atTop (𝓝 (exp (-a^2/2) * payoff (.coast h :: cs) u)) := by
  let v := PeriodicIVP.flow.value u h
  let z (n : ℕ) := wave (Nat.succ_pos n) a
  let y (n : ℕ) := PeriodicIVP.flow.value (z n) h
  have large : Tendsto (fun n : ℕ => (n.succ:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have decay : Tendsto (fun n : ℕ => exp (-(n.succ:ℝ)^2 * h) * a) atTop (𝓝 0) := by
    have big := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp large).atTop_mul_const pos
    simpa only [Function.comp_def, neg_mul, zero_mul] using
      (tendsto_exp_neg_atTop_nhds_zero.comp big).mul_const a
  have weight : Tendsto (fun n => exp (-flowAction (z n) h)) atTop (𝓝 (exp (-a^2/2))) := by
    simp only [z, wave_action _ _ pos.le]
    simpa [neg_div] using (((decay.pow 2).const_sub (a^2)).div_const 2).neg.rexp
  have tail : Tendsto (fun n => payoff cs (addKick v (y n))) atTop (𝓝 (payoff cs v)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_
      (show Tendsto (fun n : ℕ => 3 * |exp (-(n.succ:ℝ)^2 * h) * a|) atTop (𝓝 0) by
        simpa using decay.abs.const_mul 3)
    intro n
    rw [Real.dist_eq]
    apply (payoff_lipschitz cs _ _).trans
    rw [show (addKick v (y n)).val - v.val = (y n).val from add_sub_cancel_left _ _]
    simp only [y, z, wave_flow _ _ pos.le, wave_size, le_refl]
  have lim := (weight.const_mul (exp (-flowAction u h))).mul tail
  rw [payoff_coast_of_live cs u live, mul_left_comm, ← mul_assoc]
  obtain ⟨C,cost⟩ := overlap_cost u a live
  have err : Tendsto (fun n => payoff (.coast h :: cs) (addKick u (z n)) -
      exp (-flowAction u h) * exp (-flowAction (z n) h) * payoff cs (addKick v (y n)))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) ?_
      (show Tendsto (fun n : ℕ => 5 * (C / (n.succ:ℝ))) atTop (𝓝 0) by
        simpa using ((tendsto_const_nhds (x := C)).div_atTop large).const_mul 5)
    intro n
    exact (mixed_overlap u (z n) cs live (wave_live (Nat.succ_pos n) a pos.le)).trans
      (mul_le_mul_of_nonneg_left (cost _ _) (by norm_num))
  simpa only [sub_add_cancel, zero_add] using err.add lim

private theorem opening (u : State) (a : ℝ) (cs : List Instruction) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => payoff (.coast t :: cs) (addKick u (wave (Nat.succ_pos n) a)))
      atTop (𝓝 (exp (-a^2/2) * payoff (.coast t :: cs) u)) := by
  obtain ⟨h,live,lo,hi⟩ := ((Brocot.early_attained u).and (Ioo_mem_nhdsGT ht)).exists
  have split (b : State) : payoff (.coast t :: cs) b =
      payoff (.coast h :: .coast (t-h) :: cs) b := by
    rw [← payoff_split_coast cs b lo.le (sub_nonneg.mpr hi.le), show h + (t-h) = t by ring]
  simp only [split]
  exact after_wait u a _ lo live

/-- The questions may contain arbitrary fixed kicks and waits. Only
their numerical payoff is read. A wave at frequency n+1 has constant
inverse-frequency mass |a| and discounts each fixed reply in the limit. -/
theorem across_cut (u : State) (a : ℝ) (cs : List Instruction) :
    Tendsto (fun n : ℕ => payoff cs (addKick u (wave (Nat.succ_pos n) a)))
      atTop (𝓝 (exp (-a^2/2) * payoff cs u)) := by
  induction cs generalizing u with
  | nil =>
    have eq (v : State) : payoff [.coast 1] v = payoff [] v :=
      coastValue_observable v (by norm_num)
    simpa only [eq] using opening u a [] (show (0:ℝ) < 1 by norm_num)
  | cons c cs ih =>
    cases c with
    | kick d =>
      have swap (v : State) : addKick (addKick u v) d = addKick (addKick u d) v :=
        Subtype.ext (add_right_comm _ _ _)
      simp only [payoff_kick, swap]
      exact ih (addKick u d)
    | coast t =>
      rcases lt_trichotomy t 0 with neg | rfl | pos
      · have dead (v : State) : payoff (.coast t :: cs) v = 0 :=
          payoff_coast_of_dead cs v (fun live => neg.not_ge live.1)
        simp only [dead, mul_zero]
        exact tendsto_const_nhds
      · simp only [History.payoff_zero_coast]
        exact ih u
      exact opening u a cs pos

/-- Any finite list of questions with a separate positive
tolerance per question can be met by a single sufficiently high wave. -/
theorem finite_questions {ι : Type*} [Fintype ι] (u : State) (a : ℝ)
    (ask : ι → List Instruction) (tol : ι → ℝ) (pos : ∀ i, 0 < tol i) :
    ∀ᶠ n : ℕ in atTop, ∀ i, |payoff (ask i) (addKick u (wave (Nat.succ_pos n) a)) -
      exp (-a^2/2) * payoff (ask i) u| < tol i := by
  apply eventually_all.mpr
  intro i
  simpa only [Real.dist_eq] using
    (Metric.tendsto_nhds.mp (across_cut u a (ask i)) (tol i) (pos i))

/-- Keep even the replies chosen by the original reader, provided
all of them were strictly inside their error bars. -/
theorem same_replies {ι : Type*} [Fintype ι] (u : State) (a : ℝ)
    (ask : ι → List Instruction) (reply tol : ι → ℝ)
    (fits : ∀ i, |exp (-a^2/2) * payoff (ask i) u - reply i| < tol i) :
    ∀ᶠ n : ℕ in atTop, ∀ i, |payoff (ask i) (addKick u (wave (Nat.succ_pos n) a)) -
      reply i| < tol i := by
  apply eventually_all.mpr
  intro i
  exact ((across_cut u a (ask i)).sub_const (reply i)).abs.eventually_lt_const (fits i)

end
end APulso.Shear
