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

/-- A strict margin in the reference discount certifies arrival and
controls the combined discount and velocity error at the horizon.
The price uses the reference discount at each time. -/
theorem ForcedOn.coast_of_residual {r : ℝ → ℝ} (hv : ForcedOn v f r T) (ht : 0 ≤ T)
    (x : State) :
    let p := pathWeight (fun s => wiener (v s).val)
    let E := 3 * minusOne (x.val - (v 0).val) + 3 * ∫ t in 0..T, p t * r t
    E < p T → T ∈ (flowPrefix x).attained ∧
      |exp (-flowAction x T) - p T| + 3 * p T * trajectoryDistance x v T ≤ E := by
  intro p E low
  have live : T ∈ (flowPrefix x).attained := by
    by_contra dead
    have h := stable_one.coast_residual x v f r ht hv.regular hv.continuous_price
      hv.nonneg hv.equation hv.price
    dsimp only at h
    rw [coastValue_of_dead _ dead, mul_one, zero_sub, abs_neg, abs_of_pos (pathWeight_pos _ _)] at h
    exact low.not_ge h
  have mass := (path_masses hv.regular (fun s _ => (v s).property.1.1)
    (fun _ _ _ => rfl)).2.1
  have mono := pathWeight_antitone mass
  have nn (t : ℝ) (h : t ∈ Icc 0 T) : 0 ≤ p t * r t :=
    mul_nonneg (pathWeight_pos _ _).le (hv.nonneg t h)
  have stopped (s : ℝ) (hs : s ∈ Icc 0 T)
      (stop : ∀ t ∈ Icc 0 s, trajectoryDistance x v t ≤ 1/3) :
      |p s - exp (-flowAction x s)| + 3*p s*trajectoryDistance x v s ≤ E := by
    have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have h := trajectory_stopped x v f r hs.1
      ((exactWeight x).live_prefix hs.1 hs.2 live).2
      (hv.regular.mono sub) (hv.continuous_price.mono sub)
      (fun t h => hv.equation t ⟨h.1,h.2.trans_le hs.2⟩)
      (fun t h => hv.price t ⟨h.1,h.2.trans_le hs.2⟩) stop
    have cost : (∫ t in 0..s, p t * r t) ≤ ∫ t in 0..T, p t * r t :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        ((ae_restrict_mem measurableSet_Ioc).mono (fun t h => nn t ⟨h.1.le,h.2⟩))
        (((pathWeight_regular ht mass).1.mul hv.continuous_price).intervalIntegrable_of_Icc ht)
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left cost (by norm_num)))
  rw [abs_sub_comm]
  refine ⟨live, stopped T (right_mem_Icc.mpr ht) ?_⟩
  apply no_contact
  · exact (difference_masses (PeriodicIVP.flow.continuous3 x T ht live.2) hv.regular).1
  · rw [trajectoryDistance, PeriodicIVP.flow.initial]
    have upper : p T ≤ 1 := by
      simpa only [pathWeight_zero] using mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    unfold E at low
    linarith only [low,upper,intervalIntegral.integral_nonneg (μ := volume) ht nn]
  intro s hs pre
  have order : p T ≤ p s := mono hs (right_mem_Icc.mpr ht) hs.2
  apply (mul_lt_mul_iff_right₀ (show 0 < p s from pathWeight_pos _ _)).mp
  linarith only [stopped s hs pre, low, order, abs_nonneg (p s - exp (-flowAction x s))]

/-- For a constant price rate, the residual costs at most three copies
of the rate times duration. Changing the target discount costs two more. -/
theorem ForcedOn.tracks_coast (hv : ForcedOn v f (fun _ => r) T) (ht : 0 ≤ T)
    (pos : 0 < q) (le : q ≤ 1)
    (gap : |pathWeight (fun x => wiener (v x).val) T - q| ≤ r*T) :
    Tracks [.coast T] (v 0) (v T) q (5*r*T) := by
  let p := pathWeight (fun s => wiener (v s).val)
  change |p T - q| ≤ r*T at gap
  have hr : 0 ≤ r := hv.nonneg 0 (left_mem_Icc.mpr ht)
  have cost : (∫ t in 0..T, p t * r) ≤ T*r := hv.discounted_price_le ht
  refine ⟨pos,le,by positivity,?_⟩
  intro x small
  have low : 3 * minusOne (x.val-(v 0).val) + 3 * (∫ t in 0..T, p t * r) < p T := by
    linarith only [small,(abs_le.mp gap).1,mul_nonneg hr ht,cost]
  obtain ⟨live, err⟩ := hv.coast_of_residual ht x low
  refine ⟨_,.coast .start T live,rfl,?_⟩
  let X := trajectoryDistance x v T
  have nn : 0 ≤ X := minusOne_nonneg _
  have changeQ := mul_le_mul_of_nonneg_right
    (show q-p T ≤ r*T by linarith only [(abs_le.mp gap).1]) nn
  have weight : |exp (-flowAction x T)-q| ≤ |exp (-flowAction x T) - p T| + r*T := by
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl gap)
  change |exp (-(0 + flowAction x T))-q| + q*(3*X) ≤ _
  rw [zero_add]
  change |exp (-flowAction x T) - p T| + 3*p T*X ≤ _ at err
  have lo : X ≤ 1/3 := by
    apply (mul_le_mul_iff_right₀ (show 0 < p T from pathWeight_pos _ _)).mp
    linarith only [err,low,abs_nonneg (exp (-flowAction x T) - p T)]
  linarith only [weight,err,cost,changeQ,mul_le_mul_of_nonneg_left lo (mul_nonneg hr ht)]

end
end APulso
