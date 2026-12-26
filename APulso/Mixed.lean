import APulso.Negative
import APulso.Transport

/-! Superpose two independently attained coasts. The omitted nonlinearity
and the discrepancy between the joint discount and the product of the
separate discounts are both controlled by the same overlap integral. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set MeasureTheory
noncomputable section

namespace Mixed

def path (a d : State) (s : ℝ) : State :=
  addKick (PeriodicIVP.flow.value a s) (PeriodicIVP.flow.value d s)

def rate (a d : State) (s : ℝ) : ℝ :=
  wiener (PeriodicIVP.flow.value a s).val * wiener (PeriodicIVP.flow.value d s).val

def cross (a d : State) : Coeffs := bilinear a.val d.val + bilinear d.val a.val

def defect (a d : State) (s : ℝ) : Coeffs :=
  -cross (PeriodicIVP.flow.value a s) (PeriodicIVP.flow.value d s)

theorem cross_price (a d : State) :
    NegativeBound (cross a d) (wiener a.val * wiener d.val) :=
  NegativeBound.of_sum (wiener_mixed a d).1 (wiener_mixed a d).2

theorem field_sum (a d : State) :
    vectorField 1 (addKick a d).val + -cross a d =
      vectorField 1 a.val + vectorField 1 d.val := by
  have conv (u v : State) : converges u.val v.val :=
    convolution_converges (lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2)
      (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2)
  funext k
  have h := subtract_vector_fields a.val d.val (conv a a) (conv a d) (conv d a) (conv d d) k
  simp only [vectorField, addKick, cross, PeriodicStability.laplacian, Pi.neg_apply,
    Pi.add_apply, smul_add, one_smul]
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem forced (a d : State) {t : ℝ} (ha : t ∈ (flowPrefix a).attained)
    (hd : t ∈ (flowPrefix d).attained) :
    ForcedOn (path a d) (defect a d) (rate a d) t := by
  have cv (u : State) (h : t ∈ (flowPrefix u).attained) :=
    PeriodicIVP.flow.continuous3 u t h.1 h.2
  have mass (u : State) (h : t ∈ (flowPrefix u).attained) :=
    (path_masses (cv u h) (fun s _ => (PeriodicIVP.flow.value u s).property.1.1)
      (fun _ _ _ => rfl)).2.1
  constructor
  · apply ((cv a ha).add (cv d hd)).congr
    intro s _
    apply lp.ext
    funext k
    exact smul_add (length k ^ 3) ((PeriodicIVP.flow.value a s).val k)
      ((PeriodicIVP.flow.value d s).val k)
  · exact (mass a ha).mul (mass d hd)
  · intro s _
    exact mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  · intro s hs k
    have der (u : State) (h : t ∈ (flowPrefix u).attained) :=
      OpeningWeight.coefficient_right PeriodicIVP.flow u k hs.1
        (fun n hn => hs.2.trans (h.2 n hn))
    have eq := congrFun (field_sum (PeriodicIVP.flow.value a s)
      (PeriodicIVP.flow.value d s)) k
    rw [Pi.add_apply, Pi.add_apply] at eq
    rw [path, defect, eq]
    exact (der a ha).add (der d hd)
  · exact fun _ _ => (cross_price _ _).neg

/-- Both constructive addition and cancellation are possible in a row. -/
theorem density_gap (a d : State) :
    |wiener (addKick a d).val ^ 2 - (wiener a.val ^ 2 + wiener d.val ^ 2)| ≤
      2 * (wiener a.val * wiener d.val) := by
  let w := wiener (addKick a d).val
  have ha := wiener_gap (addKick a d) a
  have hd := wiener_gap (addKick a d) d
  rw [show (addKick a d).val - a.val = d.val from add_sub_cancel_left _ _] at ha
  rw [show (addKick a d).val - d.val = a.val from add_sub_cancel_right _ _] at hd
  have nn : 0 ≤ w := tsum_nonneg fun _ => norm_nonneg _
  have low : |wiener a.val - wiener d.val| ≤ w := by
    rw [abs_le] at ha hd ⊢
    constructor <;> linarith only [ha.1, hd.1]
  have high : w ≤ wiener a.val + wiener d.val := by linarith only [(abs_le.mp ha).2]
  rw [abs_le]
  constructor
  · linarith only [sq_le_sq.mpr (low.trans (le_abs_self _))]
  · linarith only [pow_le_pow_left₀ nn high 2]

theorem discount_gap (a d : State) {t : ℝ} (ha : t ∈ (flowPrefix a).attained)
    (hd : t ∈ (flowPrefix d).attained) :
    let p := pathWeight (fun s => wiener (path a d s).val)
    |p t - Real.exp (-flowAction a t) * Real.exp (-flowAction d t)| ≤
      2 * ∫ s in 0..t, rate a d s := by
  intro p
  let M (s : ℝ) := wiener (path a d s).val
  have hv := forced a d ha hd
  have c : ContinuousOn M (Icc 0 t) := (path_masses hv.regular
    (fun s _ => (path a d s).property.1.1) (fun _ _ _ => rfl)).2.1
  have ca := density_cont a ha.1 ha.2
  have cd := density_cont d hd.1 hd.2
  have act (u : State) : 0 ≤ flowAction u t :=
    intervalIntegral.integral_nonneg ha.1 (fun _ _ => sq_nonneg _)
  have lo := intervalIntegral.integral_nonneg (f := fun s => M s ^ 2) (μ := volume)
    ha.1 (fun s _ => sq_nonneg _)
  rw [← Real.exp_add, ← neg_add]
  apply (Transport.exp_gap lo (add_nonneg (act a) (act d))).trans
  unfold flowAction
  rw [← intervalIntegral.integral_add (ca.intervalIntegrable_of_Icc ha.1)
      (cd.intervalIntegrable_of_Icc ha.1),
    ← intervalIntegral.integral_sub (f := fun s => M s ^ 2)
      (g := fun s => flowDensity a s + flowDensity d s)
      ((c.pow 2).intervalIntegrable_of_Icc ha.1)
      ((ca.add cd).intervalIntegrable_of_Icc ha.1),
    ← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs ha.1).trans
  exact intervalIntegral.integral_mono_on ha.1
    (((c.pow 2).sub (ca.add cd)).abs.intervalIntegrable_of_Icc ha.1)
    ((hv.continuous_price.const_mul 2).intervalIntegrable_of_Icc ha.1)
    (fun _ _ => density_gap _ _)

theorem overlap_bound (a d : State) {t L : ℝ} (ha : t ∈ (flowPrefix a).attained)
    (hd : t ∈ (flowPrefix d).attained) (hL : 0 < L) :
    2 * (∫ s in 0..t, rate a d s) ≤ L * flowAction a t + flowAction d t / L := by
  have ca := (density_cont a ha.1 ha.2).const_mul L
  have cd := (density_cont d hd.1 hd.2).div_const L
  unfold flowAction
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_add
      (ca.intervalIntegrable_of_Icc ha.1) (cd.intervalIntegrable_of_Icc ha.1)]
  apply intervalIntegral.integral_mono_on ha.1
    (((forced a d ha hd).continuous_price.const_mul 2).intervalIntegrable_of_Icc ha.1)
    ((ca.add cd).intervalIntegrable_of_Icc ha.1)
  intro s _
  unfold rate flowDensity
  rw [← mul_assoc, Pi.add_apply, div_eq_mul_one_div, mul_comm _ (1/L)]
  exact Transport.young _ _ hL

end Mixed

open Mixed in
/-- The interaction costs three copies of the overlap in the equation
and two in the discount. The suffix is arbitrary. -/
theorem mixed_overlap (a d : State) (cs : List Instruction) {t : ℝ}
    (ha : t ∈ (flowPrefix a).attained) (hd : t ∈ (flowPrefix d).attained) :
    |payoff (.coast t :: cs) (addKick a d) -
      Real.exp (-flowAction a t) * Real.exp (-flowAction d t) *
        payoff cs (addKick (PeriodicIVP.flow.value a t) (PeriodicIVP.flow.value d t))| ≤
      5 * ∫ s in 0..t, rate a d s := by
  let p := pathWeight (fun s => wiener (path a d s).val)
  let F := payoff cs (path a d t)
  have hv := forced a d ha hd
  have c := (path_masses hv.regular
    (fun s _ => (path a d s).property.1.1) (fun _ _ _ => rfl)).2.1
  have cp : ContinuousOn p (Icc 0 t) := (pathWeight_regular ha.1 c).1
  have cmp : |payoff (.coast t :: cs) (addKick a d) - p t * F| ≤
      3 * ∫ s in 0..t, p s * rate a d s := by
    have h := payoff_residual cs (addKick a d) _ _ _ ha.1 hv.regular
      hv.continuous_price hv.nonneg hv.equation hv.price
    rw [show path a d 0 = addKick a d by simp only [Mixed.path, PeriodicIVP.flow.initial]] at h
    simpa only [sub_self, minusOne, negativeRow, Pi.zero_apply, norm_zero,
      mul_zero, tsum_zero, zero_add] using h
  have upper : (∫ s in 0..t, p s * rate a d s) ≤ ∫ s in 0..t, rate a d s := by
    apply intervalIntegral.integral_mono_on ha.1
      ((cp.mul hv.continuous_price).intervalIntegrable_of_Icc ha.1)
      (hv.continuous_price.intervalIntegrable_of_Icc ha.1)
    intro s hs
    apply mul_le_of_le_one_left (hv.nonneg _ hs)
    simpa only [pathWeight_zero] using
      pathWeight_antitone c (left_mem_Icc.mpr ha.1) hs hs.1
  have gap : |p t * F - Real.exp (-flowAction a t) * Real.exp (-flowAction d t) * F| ≤
      2 * ∫ s in 0..t, rate a d s := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ F from payoff_nonneg _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (payoff_le_one _ _)).trans
      (discount_gap a d ha hd)
  apply (abs_sub_le _ (p t * F) _).trans
  apply (add_le_add cmp gap).trans
  linarith only [upper]

/-- A bound using just the two separate actions. -/
theorem mixed_coast (a d : State) (cs : List Instruction) {t L : ℝ}
    (ha : t ∈ (flowPrefix a).attained) (hd : t ∈ (flowPrefix d).attained) (hL : 0 < L) :
    |payoff (.coast t :: cs) (addKick a d) -
      Real.exp (-flowAction a t) * Real.exp (-flowAction d t) *
        payoff cs (addKick (PeriodicIVP.flow.value a t) (PeriodicIVP.flow.value d t))| ≤
      3 * (L * flowAction a t + flowAction d t / L) := by
  apply (mixed_overlap a d cs ha hd).trans
  have nn := intervalIntegral.integral_nonneg (μ := volume) ha.1 (Mixed.forced a d ha hd).nonneg
  linarith only [nn, Mixed.overlap_bound a d ha hd hL]

end
end APulso
