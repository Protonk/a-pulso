import APulso.Pulse

/-! A strict budget controls the accumulated action and an entire unforced
tail. On a supplied regular forced path, Toromi's residual estimate prices
the discounted switch-off value on every subinterval. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set MeasureTheory
noncomputable section

/-- Once the force is switched off at `b`, the past action `A` and every
future unforced prefix fit under the same ceiling. -/
theorem switchOff_of_bound {a b : State} {A C : ℝ}
    (bound : |Real.exp (-A) * observable b - observable a| ≤ C)
    (small : C < observable a) :
    PeriodicIVP.flow.limit b = none ∧
      ∀ τ : ℝ, 0 ≤ τ → A + flowAction b τ ≤ -Real.log (observable a - C) := by
  have lower : observable a - C ≤ Real.exp (-A) * observable b := by
    linarith only [(abs_le.mp bound).1]
  have pos := sub_pos.mpr small
  have life := global_of_pos b (pos_of_mul_pos_right (pos.trans_le lower) (Real.exp_pos _).le)
  refine ⟨life, fun τ hτ => ?_⟩
  have live : τ ∈ (flowPrefix b).attained := ⟨hτ, by simp [before, life]⟩
  have tail : observable b ≤ Real.exp (-flowAction b τ) := G_le_prefix _ live
  have h := Real.log_le_log pos (lower.trans
    (mul_le_mul_of_nonneg_left tail (Real.exp_pos _).le))
  rw [← Real.exp_add, Real.log_exp] at h
  linarith only [h]

theorem History.switchOff {a b : State} (w : History a b) (small : w.cost < observable a) :
    PeriodicIVP.flow.limit b = none ∧
      ∀ τ : ℝ, 0 ≤ τ → w.action + flowAction b τ ≤ -Real.log (observable a - w.cost) :=
  switchOff_of_bound w.bound small

/-- A supplied regular solution on [0,H] with projected force `f`.
The price rate `r` must cover every finite set of signed Fourier rows. -/
structure ForcedOn (v : ℝ → State) (f : ℝ → Coeffs) (r : ℝ → ℝ) (H : ℝ) : Prop where
  regular : ContinuousOn (fun t => hilbert3 (v t)) (Icc 0 H)
  continuous_price : ContinuousOn r (Icc 0 H)
  nonneg : ∀ t ∈ Icc 0 H, 0 ≤ r t
  equation : ∀ t ∈ Ico 0 H, ∀ k, HasDerivWithinAt (fun s => (v s).val k)
    (vectorField 1 (v t).val k + f t k) (Ici t) t
  price : ∀ t ∈ Ico 0 H, ∀ S : Finset Sobolev.Lattice, (∑ k ∈ S, negativeRow (f t) k) ≤ r t

namespace ForcedOn
variable {v : ℝ → State} {f : ℝ → Coeffs} {r : ℝ → ℝ} {H s t : ℝ}

/-- The multiplier on both sides is measured from time zero. -/
theorem increment (hv : ForcedOn v f r H) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) :
    let p := pathWeight (fun x => wiener (v x).val)
    |p t * observable (v t) - p s * observable (v s)| ≤ 3 * ∫ x in s..t, p x * r x := by
  intro p
  let M (x : ℝ) := wiener (v x).val
  let q := pathWeight (fun x => M (s + x))
  have h := sub_nonneg.mpr hst
  have shift : MapsTo (fun x => s + x) (Icc 0 (t - s)) (Icc 0 H) := by
    intro x hx
    exact ⟨add_nonneg hs hx.1, by linarith only [hx.2, ht]⟩
  have right : MapsTo (fun x => s + x) (Ico 0 (t - s)) (Ico 0 H) := by
    intro x hx
    exact ⟨add_nonneg hs hx.1, by linarith only [hx.2, ht]⟩
  -- Apply the residual theorem with no mismatch at the new origin.
  have cmp : |observable (v s) - q (t - s) * observable (v t)| ≤
      3 * ∫ x in 0..t - s, q x * r (s + x) := by
    have c := observable_residual (v s) (fun x => v (s + x)) (fun x => f (s + x))
      (fun x => r (s + x)) h
      (hv.regular.comp (by fun_prop) shift) (hv.continuous_price.comp (by fun_prop) shift)
      (fun x hx => hv.nonneg _ (shift hx)) (by
        intro x hx k
        have d : HasDerivWithinAt (fun y => s + y) 1 (Ici x) x :=
          ((hasDerivAt_id x).const_add s).hasDerivWithinAt
        simpa only [Function.comp_def, one_smul] using
          (hv.equation _ (right hx) k).scomp x d
            (fun y hy => show s + x ≤ s + y from add_le_add le_rfl hy))
      (fun x hx => hv.price _ (right hx))
    simpa only [add_zero, add_sub_cancel, sub_self, minusOne, negativeRow, Pi.zero_apply,
      norm_zero, mul_zero, tsum_zero, zero_add] using c
  -- Reinsert the multiplier accumulated before s, including in the integral.
  have cm : ContinuousOn M (Icc 0 H) :=
    (path_masses hv.regular (fun x _ => (v x).property.1.1) (fun _ _ _ => rfl)).2.1
  have split (x : ℝ) (hx : x ∈ Icc 0 (t - s)) : p s * q x = p (s + x) := by
    have le : s ≤ s + x := le_add_of_nonneg_right hx.1
    unfold p q pathWeight
    rw [← Real.exp_add, ← neg_add, intervalIntegral.integral_comp_add_left (fun y => M y ^ 2) s,
      add_zero, intervalIntegral.integral_add_adjacent_intervals (f := fun y => M y ^ 2)
        (((cm.pow 2).mono (Icc_subset_Icc_right (hst.trans ht))).intervalIntegrable_of_Icc hs)
        (((cm.pow 2).mono (Icc_subset_Icc hs (shift hx).2)).intervalIntegrable_of_Icc le)]
  have endpoint : p s * q (t - s) = p t := by simpa using split _ ⟨h, le_rfl⟩
  calc
    _ = p s * |observable (v s) - q (t - s) * observable (v t)| := by
      have ps : 0 < p s := pathWeight_pos M s
      rw [abs_sub_comm, ← endpoint, mul_assoc, ← mul_sub, abs_mul, abs_of_pos ps]
    _ ≤ p s * (3 * ∫ x in 0..t - s, q x * r (s + x)) :=
      mul_le_mul_of_nonneg_left cmp (pathWeight_pos _ _).le
    _ = 3 * ∫ x in 0..t - s, p (s + x) * r (s + x) := by
      rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h]
      intro x hx
      simp only [← mul_assoc, split x hx]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left (fun y => p y * r y) s, add_zero, add_sub_cancel]

/-- Switch off at any chosen time in the supplied interval. -/
theorem switchOff (hv : ForcedOn v f r H) (ht : t ∈ Icc 0 H)
    (small : 3 * (∫ x in 0..t, pathWeight (fun y => wiener (v y).val) x * r x) <
      observable (v 0)) :
    let p := pathWeight (fun x => wiener (v x).val)
    PeriodicIVP.flow.limit (v t) = none ∧ ∀ τ : ℝ, 0 ≤ τ →
      (∫ x in 0..t, wiener (v x).val ^ 2) + flowAction (v t) τ ≤
        -Real.log (observable (v 0) - 3 * (∫ x in 0..t, p x * r x)) := by
  apply switchOff_of_bound _ small
  simpa only [pathWeight_zero, one_mul, pathWeight, intervalIntegral.integral_same,
    neg_zero, Real.exp_zero] using hv.increment le_rfl ht.1 ht.2

end ForcedOn
end
end APulso
