import APulso.Track
import APulso.CoastDistance

/-! A reference path with a small residual certifies attainment by an
unforced coast, even with initial error. The reference discount can
be replaced at the cost of twice the error in that discount. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set MeasureTheory Real
noncomputable section

variable {v : ℝ → State} {f : ℝ → Coeffs} {r T q : ℝ}

theorem ForcedOn.tracks_coast (hv : ForcedOn v f (fun _ => r) T) (ht : 0 ≤ T)
    (pos : 0 < q) (le : q ≤ 1)
    (gap : |pathWeight (fun x => wiener (v x).val) T - q| ≤ r*T) :
    Tracks [.coast T] (v 0) (v T) q (5*r*T) := by
  let p := pathWeight (fun s => wiener (v s).val)
  change |p T - q| ≤ r*T at gap
  have hr : 0 ≤ r := hv.nonneg 0 (left_mem_Icc.mpr ht)
  have mass := (path_masses hv.regular (fun s _ => (v s).property.1.1)
    (fun _ _ _ => rfl)).2.1
  have mono := pathWeight_antitone mass
  have cost (s : ℝ) (hs : s ∈ Icc 0 T) : (∫ t in 0..s, p t * r) ≤ r*T := by
    have cp : ContinuousOn p (Icc 0 s) := (pathWeight_regular ht mass).1.mono
      (Icc_subset_Icc_right hs.2)
    calc
      _ ≤ ∫ _ in (0:ℝ)..s, r := by
        apply intervalIntegral.integral_mono_on hs.1
          ((cp.mul continuousOn_const).intervalIntegrable_of_Icc hs.1) intervalIntegrable_const
        intro t h
        apply mul_le_of_le_one_left hr
        simpa only [pathWeight_zero] using mono (left_mem_Icc.mpr ht)
          (show t ∈ Icc 0 T from ⟨h.1,h.2.trans hs.2⟩) h.1
      _ ≤ r*T := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left hs.2 hr
  refine ⟨pos,le,by positivity,?_⟩
  intro x small
  have low : 3 * minusOne (x.val-(v 0).val) + 3*r*T < p T := by
    linarith only [small,(abs_le.mp gap).1,mul_nonneg hr ht]
  -- Cancelling the reference endpoint exposes the entire discount.
  have live : T ∈ (flowPrefix x).attained := by
    by_contra dead
    have h := payoff_residual [.kick (cancel (v T))] x v _ _ ht hv.regular
      hv.continuous_price hv.nonneg hv.equation hv.price
    have cancelG : observable (addKick (v T) (cancel (v T))) = 1 := by
      apply observable_at_zero
      change (v T).val + (cancel (v T)).val = 0
      rw [cancel_val,add_neg_cancel]
    dsimp only at h
    rw [payoff_coast_of_dead _ _ dead, payoff_kick, payoff, cancelG, mul_one, zero_sub,
      abs_neg,abs_of_pos (pathWeight_pos _ _)] at h
    change p T ≤ 3 * minusOne (x.val-(v 0).val) + 3 * (∫ t in 0..T, p t * r) at h
    linarith only [h,low,cost T (right_mem_Icc.mpr ht)]
  have stopped (s : ℝ) (hs : s ∈ Icc 0 T)
      (stop : ∀ t ∈ Icc 0 s, trajectoryDistance x v t ≤ 1/3) :
      |p s - exp (-flowAction x s)| + 3*p s*trajectoryDistance x v s ≤
        3 * minusOne (x.val-(v 0).val) + 3*r*T := by
    have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have h := trajectory_stopped x v f (fun _ => r) hs.1
      ((exactWeight x).live_prefix hs.1 hs.2 live).2
      (hv.regular.mono sub) continuousOn_const
      (fun t h => hv.equation t ⟨h.1,h.2.trans_le hs.2⟩)
      (fun t h => hv.price t ⟨h.1,h.2.trans_le hs.2⟩) stop
    exact h.trans (add_le_add le_rfl (by
      change 3 * (∫ t in 0..s, p t * r) ≤ 3*r*T
      linarith only [cost s hs]))
  have stop : ∀ t ∈ Icc 0 T, trajectoryDistance x v t ≤ 1/3 := by
    apply no_contact
    · exact (difference_masses (PeriodicIVP.flow.continuous3 x T ht live.2) hv.regular).1
    · rw [trajectoryDistance, PeriodicIVP.flow.initial]
      linarith only [small,le,mul_nonneg hr ht]
    intro s hs pre
    have order : p T ≤ p s := mono hs (right_mem_Icc.mpr ht) hs.2
    apply (mul_lt_mul_iff_right₀ (show 0 < p s from pathWeight_pos _ _)).mp
    linarith only [stopped s hs pre, low, order, abs_nonneg (p s - exp (-flowAction x s))]
  have endT := right_mem_Icc.mpr ht
  refine ⟨_,.coast .start T live,rfl,?_⟩
  let X := trajectoryDistance x v T
  have nn : 0 ≤ X := minusOne_nonneg _
  have changeQ := mul_le_mul_of_nonneg_right
    (show q-p T ≤ r*T by linarith only [(abs_le.mp gap).1]) nn
  have weight : |exp (-flowAction x T)-q| ≤ |p T - exp (-flowAction x T)| + r*T := by
    rw [abs_sub_comm (p T) _]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl gap)
  have err := stopped T endT stop
  change |exp (-(0 + flowAction x T))-q| + q*(3*X) ≤ _
  rw [zero_add]
  change |p T - exp (-flowAction x T)| + 3*p T*X ≤ _ at err
  have lo : X ≤ 1/3 := stop T endT
  linarith only [weight,err,changeQ,mul_le_mul_of_nonneg_left lo (mul_nonneg hr ht)]

end
end APulso
