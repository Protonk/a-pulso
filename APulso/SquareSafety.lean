import APulso.SquareDistance
import APulso.QuarterStability
import APulso.CoastH3
import APulso.CoastLifetime

/-! One radius works at every date of a global unforced coast when
the completions have a common bound on the third moment. On a forced
miss the same estimate prices any completion that reaches the horizon. -/

namespace APulso.SquareSafety
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime RelayRoots Set
noncomputable section

variable {a v : State} {t R D : ℝ}

theorem Z_le (a : State) : Z a ≤ ‖hilbert3 a‖ ^ 2 := by
  have mass : HasSum (fun j => ‖hilbert3 a j‖ ^ 2) (‖hilbert3 a‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (hilbert3 a)
  refine hasSum_le ?_ (Z_sum a) mass
  intro j
  change _ ≤ ‖length j ^ 3 • a.val j‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul]
  by_cases zero : j = 0
  · simp [zero, a.property.1.1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (frequency_gap zero) (by decide))
    (sq_nonneg _)

/-- A single bound for the third moment along the whole coast. -/
def cap (a : State) := (‖hilbert3 a‖ / observable a ^ 32) ^ 2

theorem coast_cap (ha : 0 < observable a) (ht : 0 ≤ t) :
    Z (PeriodicIVP.flow.value a t) ≤ cap a := by
  have live := live_of_pos ha ht
  have floor : observable a ≤ Real.exp (-flowAction a t) := G_le_prefix _ live
  refine (Z_le _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [le_div_iff₀' (pow_pos ha 32)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le floor 32)
    (norm_nonneg _)).trans (coast_h3 a live)

/-- Restarting the coast can only increase its fresh reading.
The loss to a competing state is bounded using the common head. -/
theorem fresh_lower (live : t ∈ (flowPrefix a).attained) (hr : 1 ≤ R)
    (hu : Z (PeriodicIVP.flow.value a t) ≤ D) (hv : Z v ≤ D)
    (same : ∀ j, length j ≤ R → (PeriodicIVP.flow.value a t).val j = v.val j) :
    (observable a)^((1:ℝ)/4) - 36 * Real.sqrt D / R ≤ (observable v)^((1:ℝ)/4) := by
  have rise : observable a ≤ observable (PeriodicIVP.flow.value a t) :=
    (observable_restart a live).le.trans
      (mul_le_of_le_one_left (G_nonneg _) (discount_le_one live))
  have gap := (le_abs_self _).trans ((QuarterStability.fresh _ _).trans
    (mul_le_mul_of_nonneg_left (SquareDistance.distance hr hu hv same) zero_le_two))
  rw [show 2 * (18 * Real.sqrt D / R) = 36 * Real.sqrt D / R by ring] at gap
  rw [sub_le_iff_le_add]
  exact (Real.rpow_le_rpow (G_nonneg _) rise (by norm_num : (0:ℝ) ≤ 1/4)).trans
    (sub_le_iff_le_add'.mp gap)

/-- Any common cap D works. The radius threshold is independent of t. -/
theorem safe (ha : 0 < observable a) (hr : 1 ≤ R)
    (large : 36 * Real.sqrt D / (observable a)^((1:ℝ)/4) < R) (ht : 0 ≤ t)
    (hu : Z (PeriodicIVP.flow.value a t) ≤ D) (hv : Z v ≤ D)
    (same : ∀ j, length j ≤ R → (PeriodicIVP.flow.value a t).val j = v.val j) :
    0 < observable v := by
  have small : 36 * Real.sqrt D / R < (observable a)^((1:ℝ)/4) :=
    (div_lt_iff₀' (zero_lt_one.trans_le hr)).mpr
      ((div_lt_iff₀ (Real.rpow_pos_of_pos ha _)).mp large)
  have pos := (sub_pos.mpr small).trans_le (fresh_lower (live_of_pos ha ht) hr hu hv same)
  by_contra! bad
  rw [le_antisymm bad (G_nonneg _), Real.zero_rpow (by norm_num)] at pos
  exact lt_irrefl _ pos

/-- Choose the cap and radius once, before choosing the date and completion. -/
theorem uniform (ha : 0 < observable a) :
    ∃ D R : ℝ, 0 ≤ D ∧ 1 ≤ R ∧ 36 * Real.sqrt D / (observable a)^((1:ℝ)/4) < R ∧
      (∀ t, 0 ≤ t → Z (PeriodicIVP.flow.value a t) ≤ D) ∧
      ∀ t, 0 ≤ t → ∀ v : State, Z v ≤ D →
        (∀ j, length j ≤ R → (PeriodicIVP.flow.value a t).val j = v.val j) →
        0 < observable v := by
  let r := 36 * Real.sqrt (cap a) / (observable a)^((1:ℝ)/4)
  have large : r < max 1 (r+1) := (lt_add_one r).trans_le (le_max_right _ _)
  exact ⟨cap a, max 1 (r+1), sq_nonneg _, le_max_left _ _, large, fun _ => coast_cap ha,
    fun _ ht _ => safe ha (le_max_left _ _) large ht (coast_cap ha ht)⟩

variable {s H ℓ : ℝ} {g u : ℝ → State}

/-- For a forced miss, price a successful rival from the same date.
Only the initial states of the two continuations need the moment cap. -/
theorem attainment_price (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g s H a = none) (arc : Arc u (fun r => (g r).val) s H)
    (hr : 1 ≤ R) (ha : Z a ≤ D) (hu : Z (u s) ≤ D)
    (same : ∀ j, length j ≤ R → a.val j = (u s).val j)
    (hℓ : 0 < ℓ) (large : 36 * Real.sqrt D * ℓ^((1:ℝ)/4) ≤ R) :
    Real.log ℓ ≤ ∫ r in s..H, wiener (u r).val ^ 2 := by
  apply QuarterStability.attainment_price hs cg ((forcedEndpoint_eq_none_iff hs.2).mp miss) arc hℓ
  refine (SquareDistance.distance hr hu ha (fun j hj => (same j hj).symm)).trans ?_
  have hp := zero_lt_one.trans_le hr
  have root := Real.rpow_pos_of_pos hℓ ((1:ℝ)/4)
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [large]

end
end APulso.SquareSafety
