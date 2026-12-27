import APulso.Restart
import APulso.Offset

/-! Subtract the full primitive. The discount of the corrected path
pays for its own squared Wiener mass, uniformly over attained prefixes. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set
noncomputable section

variable {v P : ℝ → State} {f : ℝ → Coeffs} {H δ : ℝ}

def impulseRate (δ m : ℝ) : ℝ := δ * (2 + δ/2 + m^2)

theorem impulse_integral {m : ℝ → ℝ} (cm : ContinuousOn m (Icc 0 H))
    (hH : 0 ≤ H) (hd : 0 ≤ δ) :
    (∫ x in (0:ℝ)..H, pathWeight m x * impulseRate δ (m x)) ≤
      δ * ((2 + δ/2)*H + 1) := by
  let p := pathWeight m
  let b := fun x => δ * ((2 + δ/2)*x - p x)
  let r := fun x => δ * ((2 + δ/2) + m x ^ 2 * p x)
  obtain ⟨cp,dp⟩ := pathWeight_regular hH cm
  have cr : ContinuousOn r (Icc 0 H) := by unfold r p; fun_prop
  have cb : ContinuousOn b (Icc 0 H) := by unfold b p; fun_prop
  have db (x) (hx : x ∈ Ioo 0 H) : HasDerivWithinAt b (r x) (Ioi x) x := by
    have d := (((hasDerivAt_id' x).const_mul (2 + δ/2)).hasDerivWithinAt.sub
      (dp x ⟨hx.1.le,hx.2⟩)).const_mul δ
    apply HasDerivWithinAt.mono _ Ioi_subset_Ici_self
    simpa only [Pi.sub_apply, mul_one, neg_mul, sub_neg_eq_add, b, r, p] using d
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hH cb db
    (cr.intervalIntegrable_of_Icc hH)
  have ci : ContinuousOn (fun x => pathWeight m x * impulseRate δ (m x)) (Icc 0 H) := by
    unfold impulseRate
    fun_prop
  apply le_trans (intervalIntegral.integral_mono_on hH (ci.intervalIntegrable_of_Icc hH)
    (cr.intervalIntegrable_of_Icc hH) ?_)
  · rw [eq]
    unfold b p
    rw [pathWeight_zero]
    linarith only [mul_nonneg hd (pathWeight_pos m H).le]
  · intro x hx
    have low := pathWeight_antitone cm (left_mem_Icc.mpr hH) hx hx.1
    rw [pathWeight_zero] at low
    unfold r p impulseRate
    linarith only [mul_le_mul_of_nonneg_left low (show 0 ≤ δ * (2 + δ/2) by positivity)]

def corrected (v P : ℝ → State) (x : ℝ) : State := stateDifference (v x) (P x)

theorem Arc.impulse_test (hv : Arc v f 0 H) {F : ℝ} (data : Input f P H F)
    (hH : 0 ≤ H) (hd : 0 ≤ δ) (origin : (P 0).val = 0)
    (small : ∀ x ∈ Icc 0 H, plusOne (P x).val ≤ δ ∧ wiener (P x).val ≤ δ)
    {φ : State → ℝ} (test : StableTest φ) :
    |arcWeight (corrected v P) 0 H * φ (corrected v P H) - coastValue H φ (v 0)| ≤
      3 * (δ * ((2 + δ/2)*H + 1)) := by
  let y := corrected v P
  let m := fun x => wiener (y x).val
  have cy : ContinuousOn (fun x => hilbert3 (y x)) (Icc 0 H) :=
    difference_cont hv.regular data.regular
  have cm : ContinuousOn m (Icc 0 H) :=
    (path_masses cy (fun x _ => (y x).property.1.1) (fun _ _ _ => rfl)).2.1
  have hy : ForcedOn y (fun x => vectorField 1 (v x).val - vectorField 1 (y x).val)
      (fun x => impulseRate δ (m x)) H := by
    refine ⟨cy, by unfold impulseRate; fun_prop, fun _ _ => by unfold impulseRate; positivity, ?_, ?_⟩
    · intro x hx k
      simpa only [Pi.sub_apply, add_sub_cancel_right, add_sub_cancel, y, corrected,
        stateDifference] using! (hv.equation x hx k).sub (data.deriv x hx k)
    · intro x hx S
      have diff : (v x).val - (y x).val = (P x).val := sub_sub_cancel _ _
      have hdif := field_difference (v x) (y x)
      have price := (hdif.1.sum_le_tsum S (fun k _ => negativeRow_nonneg _ k)).trans hdif.2
      rw [diff] at price
      obtain ⟨lin,mass⟩ := small x ⟨hx.1,hx.2.le⟩
      have nn : 0 ≤ m x := tsum_nonneg (fun _ => norm_nonneg _)
      have np : 0 ≤ wiener (P x).val := tsum_nonneg (fun _ => norm_nonneg _)
      change _ ≤ plusOne _ + m x * _ + _ at price
      unfold impulseRate
      linarith only [price, lin, mul_le_mul_of_nonneg_left mass nn,
        pow_le_pow_left₀ np mass 2, mul_nonneg hd (sq_nonneg (m x - 1)), mul_nonneg hd nn]
  have init : y 0 = v 0 := Subtype.ext (by change (v 0).val - (P 0).val = _; rw [origin,sub_zero])
  have bound := test.coast_residual (v 0) y _ _ hH hy.regular hy.continuous_price
    hy.nonneg hy.equation hy.price
  rw [abs_sub_comm]
  dsimp only at bound
  rw [init, sub_self, show minusOne 0 = 0 by simp [minusOne,negativeRow], mul_zero,zero_add] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (impulse_integral cm hH hd) (by norm_num))

theorem Arc.impulse (hv : Arc v f 0 H) {F : ℝ} (data : Input f P H F)
    (hH : 0 ≤ H) (hd : 0 ≤ δ) (origin : (P 0).val = 0)
    (small : ∀ x ∈ Icc 0 H, plusOne (P x).val ≤ δ ∧ wiener (P x).val ≤ δ) :
    |arcWeight (corrected v P) 0 H * observable (corrected v P H) - observable (v 0)| ≤
      3 * (δ * ((2 + δ/2)*H + 1)) := by
  simpa only [coastValue_observable _ hH] using hv.impulse_test data hH hd origin small stable_observable

end
end APulso
