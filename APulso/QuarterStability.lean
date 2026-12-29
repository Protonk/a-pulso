import APulso.QuarterComparison
import APulso.QuarterFlow

/-! The fourth roots of the attainment and switch-off readings are
2-Lipschitz in the inverse-frequency distance. A zero on one side
therefore imposes an action cost on any positive comparison. -/

namespace APulso.QuarterStability
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set
noncomputable section

variable {s H t : ℝ} {g u : ℝ → State}

/-- A positive value has to be the discount of an arc on the common
force. Nothing is required of the dynamics at a zero of the test. -/
theorem finite {φ : State → ℝ} {f : ℝ → Coeffs} (st : s ≤ H)
    (stable : StableTest φ) (read : QuarterFlow.Reads φ f s H) (a b : State) :
    |(φ a)^((1:ℝ)/4) - (φ b)^((1:ℝ)/4)| ≤ 2 * minusOne (a.val - b.val) := by
  apply QuarterSegment.bound stable _ a b
  intro x y η hη hx hy small cap
  obtain ⟨v,vx,hv,p⟩ := read x hx
  obtain ⟨w,wy,hw,q⟩ := read y hy
  have cmp := QuarterComparison.compare hv hw st hη
    (by rw [vx,wy,p,minusOne_sub_rev]; exact small)
    (by rw [vx,wy,p,minusOne_sub_rev]; exact cap)
  rw [vx,wy,p,q,minusOne_sub_rev] at cmp
  exact (abs_sub_le_iff.mp cmp).2

/-- Stop at the prescribed horizon. -/
theorem attainment (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H)) (a b : State) :
    |(forcedValue g s H (fun _ => 1) a)^((1:ℝ)/4) -
      (forcedValue g s H (fun _ => 1) b)^((1:ℝ)/4)| ≤ 2 * minusOne (a.val - b.val) :=
  finite hs.2 (stable_one.force hs cg) (QuarterFlow.arrival g hs.2) a b

/-- Stop after a finite unforced duration. -/
theorem coast (ht : 0 ≤ t) (a b : State) :
    |(coastValue t (fun _ => 1) a)^((1:ℝ)/4) -
      (coastValue t (fun _ => 1) b)^((1:ℝ)/4)| ≤ 2 * minusOne (a.val - b.val) :=
  finite ht (stable_one.coast t) (QuarterFlow.coast t) a b

/-- The whole unforced future, including zero readings. -/
theorem fresh (a b : State) :
    |(observable a)^((1:ℝ)/4) - (observable b)^((1:ℝ)/4)| ≤ 2 * minusOne (a.val - b.val) :=
  QuarterFlow.unforced.bound (fun _ => G_nonneg _) (fun _ ht => coast ht) a b

/-- Turn the force off at H and continue for a finite duration t. -/
theorem release (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H)) (ht : 0 ≤ t) (a b : State) :
    |(forcedValue g s H (coastValue t (fun _ => 1)) a)^((1:ℝ)/4) -
      (forcedValue g s H (coastValue t (fun _ => 1)) b)^((1:ℝ)/4)| ≤
      2 * minusOne (a.val - b.val) :=
  finite (add_nonneg (sub_nonneg.mpr hs.2) ht) ((stable_one.coast t).force hs cg)
    (QuarterFlow.release g hs.2 ht) a b

/-- Test both attainment and the full unforced future from there. -/
theorem switching (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H)) (a b : State) :
    |(forcedValue g s H observable a)^((1:ℝ)/4) -
      (forcedValue g s H observable b)^((1:ℝ)/4)| ≤ 2 * minusOne (a.val - b.val) :=
  (QuarterFlow.unforced.force g hs.2).bound
    (fun x => (stable_observable.bound g hs.2 x).1) (fun _ ht => release hs cg ht) a b

private theorem fourth (x : ℝ) (hx : 0 ≤ x) : (x^((1:ℝ)/4))^4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- A zero reading bounds the other discount by the fourth power
of twice the distance, without a smallness hypothesis. -/
theorem of_zero {x y d : ℝ} (hx : 0 ≤ x) (hy : y = 0)
    (cmp : |x^((1:ℝ)/4) - y^((1:ℝ)/4)| ≤ 2*d) : x ≤ (2*d)^4 := by
  rw [hy, Real.zero_rpow (by norm_num), sub_zero] at cmp
  have cap := pow_le_pow_left₀ (Real.rpow_nonneg hx _) ((le_abs_self _).trans cmp) 4
  rwa [fourth x hx] at cap

/-- A positive comparison at inverse-frequency distance at most
1/(2 ℓ^(1/4)) has negative log reading at least log ℓ. -/
theorem price {x y d ℓ : ℝ} (hx : 0 < x) (hy : y = 0)
    (cmp : |x^((1:ℝ)/4) - y^((1:ℝ)/4)| ≤ 2*d) (hℓ : 0 < ℓ)
    (close : d ≤ 1 / (2 * ℓ^((1:ℝ)/4))) : Real.log ℓ ≤ -Real.log x := by
  have root := Real.rpow_pos_of_pos hℓ ((1:ℝ)/4)
  have nn : 0 ≤ 2*d := (abs_nonneg _).trans cmp
  have small : 2*d ≤ (ℓ^((1:ℝ)/4))⁻¹ := by
    refine (mul_le_mul_of_nonneg_left close zero_le_two).trans_eq ?_
    field_simp
  have cap := (of_zero hx.le hy cmp).trans (pow_le_pow_left₀ nn small 4)
  rw [inv_pow, fourth ℓ hℓ.le] at cap
  have h := Real.log_le_log hx cap
  rw [Real.log_inv] at h
  linarith

/-- Compare any attained arc with a nearby initial state that
cannot attain the forced horizon under the same prescription. -/
theorem missed {a : State} (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : ¬ ∃ v : ℝ → State, v s = a ∧ Arc v (fun r => (g r).val) s H)
    (arc : Arc u (fun r => (g r).val) s H) :
    arcWeight u s H ≤ (2 * minusOne ((u s).val - a.val))^4 := by
  have cmp := attainment hs cg (u s) a
  rw [arc.value hs.2 rfl, mul_one] at cmp
  exact of_zero (arcWeight_pos _ _ _).le (forcedValue_of_failure _ miss) cmp

theorem attainment_price {a : State} {ℓ : ℝ} (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : ¬ ∃ v : ℝ → State, v s = a ∧ Arc v (fun r => (g r).val) s H)
    (arc : Arc u (fun r => (g r).val) s H) (hℓ : 0 < ℓ)
    (close : minusOne ((u s).val - a.val) ≤ 1 / (2 * ℓ^((1:ℝ)/4))) :
    Real.log ℓ ≤ ∫ r in s..H, wiener (u r).val ^ 2 := by
  have cmp := attainment hs cg (u s) a
  rw [arc.value hs.2 rfl, mul_one] at cmp
  have cost := price (arcWeight_pos u s H) (forcedValue_of_failure _ miss) cmp hℓ close
  rwa [arcWeight,Real.log_exp,neg_neg] at cost

/-- The negative logarithm of the positive terminal reading adds
the future action to the action paid between s and H. -/
theorem switching_price {a : State} {ℓ : ℝ} (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (zero : forcedValue g s H observable a = 0)
    (arc : Arc u (fun r => (g r).val) s H) (good : 0 < observable (u H))
    (hℓ : 0 < ℓ) (close : minusOne ((u s).val - a.val) ≤ 1 / (2 * ℓ^((1:ℝ)/4))) :
    Real.log ℓ ≤ (∫ r in s..H, wiener (u r).val ^ 2) - Real.log (observable (u H)) := by
  have cmp := switching hs cg (u s) a
  rw [arc.value hs.2 rfl] at cmp
  have pos := arcWeight_pos u s H
  have cost := price (mul_pos pos good) zero cmp hℓ close
  rw [Real.log_mul pos.ne' good.ne',arcWeight,Real.log_exp] at cost
  linarith

end
end APulso.QuarterStability
