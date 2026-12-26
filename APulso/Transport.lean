import APulso.Payoff
import Toromi.LifetimeComparisonApproximation

/-! Moving an insertion across one unforced segment. The reference path is
the original coast translated by a constant velocity increment. Both its
residual and the change in its discount can be paid for with elapsed time
and the original action. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set MeasureTheory
noncomputable section

theorem plusOne_nonneg (f : Coeffs) : 0 ≤ plusOne f :=
  tsum_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))

namespace Transport

/-- A translated coast, ending at the state reached by a late insertion. -/
def shifted (u d : State) (s : ℝ) : State := addKick (PeriodicIVP.flow.value u s) d

/-- The forcing needed to keep the translation fixed. -/
def defect (u d : State) (s : ℝ) : Coeffs :=
  vectorField 1 (PeriodicIVP.flow.value u s).val - vectorField 1 (shifted u d s).val

private theorem young (x y : ℝ) {l : ℝ} (hl : 0 < l) :
    2*x*y ≤ l*x^2 + 1/l*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (l*x - y)]

/-- A common bound for the change of action density and twice the
nonlinear part of the residual. The parameter trades time for action. -/
def mix (u d : State) (l s : ℝ) : ℝ :=
  (1 + 1/l) * wiener d.val ^ 2 + l * flowDensity u s

def rate (u d : State) (l s : ℝ) : ℝ := plusOne d.val + mix u d l s / 2

theorem mix_cont (u d : State) (l : ℝ) {t : ℝ} (live : t ∈ (flowPrefix u).attained) :
    ContinuousOn (mix u d l) (Icc 0 t) :=
  continuousOn_const.add ((density_cont u live.1 live.2).const_mul l)

theorem shifted_forced (u d : State) {t l : ℝ} (live : t ∈ (flowPrefix u).attained)
    (hl : 0 < l) : ForcedOn (shifted u d) (defect u d) (rate u d l) t := by
  constructor
  · apply ((PeriodicIVP.flow.continuous3 u t live.1 live.2).add
      (continuousOn_const (c := hilbert3 d))).congr
    intro s _
    apply lp.ext
    funext k
    change Sobolev.length k ^ 3 • ((PeriodicIVP.flow.value u s).val k + d.val k) =
      Sobolev.length k ^ 3 • (PeriodicIVP.flow.value u s).val k + Sobolev.length k ^ 3 • d.val k
    rw [smul_add]
  · exact continuousOn_const.add ((mix_cont u d l live).div_const 2)
  · intro s _
    unfold rate mix flowDensity
    have := plusOne_nonneg d.val
    positivity
  · intro s hs k
    simp only [defect, Pi.sub_apply, add_sub_cancel]
    exact (OpeningWeight.coefficient_right PeriodicIVP.flow u k hs.1
      (fun n hn => hs.2.trans (live.2 n hn))).add_const (d.val k)
  · intro s _ S
    let a := PeriodicIVP.flow.value u s
    have hd := field_difference (shifted u d s) a
    have h := (hd.1.sum_le_tsum S (fun k _ => negativeRow_nonneg _ k)).trans hd.2
    have sub : (shifted u d s).val - a.val = d.val := add_sub_cancel_left _ _
    rw [sub] at h
    calc
      _ = ∑ k ∈ S, negativeRow (vectorField 1 (shifted u d s).val - vectorField 1 a.val) k := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [defect, negativeRow, Pi.sub_apply, a, norm_sub_rev
          (vectorField 1 (PeriodicIVP.flow.value u s).val k) (vectorField 1 (shifted u d s).val k)]
      _ ≤ _ := by
        unfold rate mix flowDensity
        linarith only [h, young (wiener a.val) (wiener d.val) hl]

theorem mix_integral (u d : State) (l : ℝ) {t : ℝ} (live : t ∈ (flowPrefix u).attained) :
    (∫ s in 0..t, mix u d l s) =
      (1 + 1/l) * wiener d.val ^ 2 * t + l * flowAction u t := by
  unfold mix flowAction
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (((density_cont u live.1 live.2).const_mul l).intervalIntegrable_of_Icc live.1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul,
    mul_comm t]

/-- The discounted residual costs at most this affine function of the
original clock and action after evaluating the mixture integral. -/
theorem residual_bound (u d : State) {t l : ℝ} (live : t ∈ (flowPrefix u).attained)
    (hl : 0 < l) :
    let p := pathWeight (fun s => wiener (shifted u d s).val)
    (∫ s in 0..t, p s * rate u d l s) ≤
      plusOne d.val * t + (∫ s in 0..t, mix u d l s) / 2 := by
  intro p
  have hv := shifted_forced u d live hl
  have c := (path_masses hv.regular
    (fun s _ => (shifted u d s).property.1.1) (fun _ _ _ => rfl)).2.1
  have cp : ContinuousOn p (Icc 0 t) := (pathWeight_regular live.1 c).1
  have cr := hv.continuous_price
  calc
    _ ≤ ∫ s in 0..t, rate u d l s := by
      apply intervalIntegral.integral_mono_on live.1
        ((cp.mul cr).intervalIntegrable_of_Icc live.1) (cr.intervalIntegrable_of_Icc live.1)
      intro s hs
      apply mul_le_of_le_one_left (hv.nonneg _ hs)
      simpa only [pathWeight_zero] using
        pathWeight_antitone c (left_mem_Icc.mpr live.1) hs hs.1
    _ = _ := by
      unfold rate
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (((mix_cont u d l live).div_const 2).intervalIntegrable_of_Icc live.1),
        intervalIntegral.integral_const, intervalIntegral.integral_div, sub_zero, smul_eq_mul,
        mul_comm t]

private theorem exp_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have one (a b : ℝ) (ha : 0 ≤ a) : Real.exp (-a) - Real.exp (-b) ≤ |a - b| := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
    rw [← Real.exp_add, show -a + (a - b) = -b by ring] at h
    have e := mul_le_mul_of_nonneg_left (neg_le_abs (a-b)) (Real.exp_pos (-a)).le
    have m := mul_le_of_le_one_left (abs_nonneg (a-b))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    linarith only [h, e, m]
  exact abs_sub_le_iff.mpr ⟨one x y hx, by rw [abs_sub_comm x]; exact one y x hy⟩

theorem density_gap (u d : State) (s : ℝ) {l : ℝ} (hl : 0 < l) :
    |wiener (shifted u d s).val ^ 2 - flowDensity u s| ≤ mix u d l s := by
  let a := PeriodicIVP.flow.value u s
  let x := wiener a.val
  let y := wiener (shifted u d s).val
  have h := wiener_gap (shifted u d s) a
  rw [show (shifted u d s).val - a.val = d.val from add_sub_cancel_left _ _] at h
  have sq := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h.trans (le_abs_self _)))
    (show 0 ≤ 1 + 1/l by positivity)
  change |y^2 - x^2| ≤ (1 + 1/l) * wiener d.val ^ 2 + l * x^2
  rw [abs_le]
  constructor
  · linarith only [sq, young x (x-y) hl, sq_nonneg (x-y)]
  · linarith only [sq, young x (y-x) hl]

/-- The two discount factors use different paths. -/
theorem discount_gap (u d : State) {t l : ℝ} (live : t ∈ (flowPrefix u).attained)
    (hl : 0 < l) :
    let p := pathWeight (fun s => wiener (shifted u d s).val)
    |p t - Real.exp (-flowAction u t)| ≤ ∫ s in 0..t, mix u d l s := by
  intro p
  let M (s : ℝ) := wiener (shifted u d s).val
  have c : ContinuousOn M (Icc 0 t) := (path_masses (shifted_forced u d live hl).regular
    (fun s _ => (shifted u d s).property.1.1) (fun _ _ _ => rfl)).2.1
  have lo := intervalIntegral.integral_nonneg (f := fun s => M s ^ 2) (μ := volume)
    live.1 (fun s _ => sq_nonneg _)
  have act : 0 ≤ flowAction u t :=
    intervalIntegral.integral_nonneg live.1 (fun _ _ => sq_nonneg _)
  apply (exp_gap lo act).trans
  have ca := density_cont u live.1 live.2
  unfold flowAction
  rw [← intervalIntegral.integral_sub (f := fun s => M s ^ 2)
    ((c.pow 2).intervalIntegrable_of_Icc live.1)
    (ca.intervalIntegrable_of_Icc live.1)]
  apply (intervalIntegral.abs_integral_le_integral_abs live.1).trans
  exact intervalIntegral.integral_mono_on live.1
    (((c.pow 2).sub ca).abs.intervalIntegrable_of_Icc live.1)
    ((mix_cont u d l live).intervalIntegrable_of_Icc live.1) (fun s _ => density_gap u d s hl)

end Transport

open Transport in
/-- Move one insertion across a live segment before any common continuation.
Only the coast *without* the insertion is required to be attained. -/
theorem commute_coast_param (u d : State) (cs : List Instruction) {t l : ℝ}
    (live : t ∈ (flowPrefix u).attained) (hl : 0 < l) :
    |payoff (.kick d :: .coast t :: cs) u - payoff (.coast t :: .kick d :: cs) u| ≤
      (3 * plusOne d.val + (5/2 + 5/(2*l)) * wiener d.val ^ 2) * t +
        (5*l/2) * flowAction u t := by
  let p := pathWeight (fun s => wiener (shifted u d s).val)
  let F := payoff cs (shifted u d t)
  have hv := shifted_forced u d live hl
  have cmp : |payoff (.coast t :: cs) (addKick u d) - p t * F| ≤
      3 * ∫ s in 0..t, p s * rate u d l s := by
    have h := payoff_residual cs (addKick u d) _ _ _ live.1 hv.regular
      hv.continuous_price hv.nonneg hv.equation hv.price
    rw [show shifted u d 0 = addKick u d by simp only [shifted, PeriodicIVP.flow.initial]] at h
    simpa only [sub_self, minusOne, negativeRow, Pi.zero_apply, norm_zero,
      mul_zero, tsum_zero, zero_add] using h
  have gap : |p t * F - Real.exp (-flowAction u t) * F| ≤ ∫ s in 0..t, mix u d l s := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ F from payoff_nonneg _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (payoff_le_one _ _)).trans
      (discount_gap u d live hl)
  rw [payoff_kick, payoff_coast_of_live _ _ live, payoff_kick]
  apply (abs_sub_le _ (p t * F) _).trans
  apply (add_le_add cmp gap).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (residual_bound u d live hl)
    (by norm_num : (0 : ℝ) ≤ 3)) le_rfl).trans
  rw [mix_integral u d l live]
  exact le_of_eq (by field_simp; ring)

/-- Equal weighting of time and action. -/
theorem commute_coast (u d : State) (cs : List Instruction) {t : ℝ}
    (live : t ∈ (flowPrefix u).attained) :
    |payoff (.kick d :: .coast t :: cs) u - payoff (.coast t :: .kick d :: cs) u| ≤
      (3 * plusOne d.val + 5 * wiener d.val ^ 2) * t + (5/2) * flowAction u t := by
  apply (commute_coast_param u d cs live (by norm_num : (0 : ℝ) < 1)).trans
  exact le_of_eq (by ring)

end
end APulso
