import APulso.SquareSafety
import APulso.SquareWeights

/-! A screened split supplies one radius for two uses. It contains
every coefficient in the screened graph. Agreement to that radius
also prices any rival which attains a horizon missed by the original. -/

namespace APulso.SquarePrice
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set RelayRoots RelayOrders RelayPositive
noncomputable section

variable {S α a b T ℓ : ℝ} {x y : State}

/-- Every retained key fits even the smallest retained radius. -/
theorem contains (hS : 0 ≤ S) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (low : a * S^((2:ℝ)/7) ≤ ℓ) (wide : b ≤ T * a^2) :
    b * S^((4:ℝ)/7) ≤ T * ℓ^2 := by
  calc
    _ ≤ T * a^2 * S^((4:ℝ)/7) := mul_le_mul_of_nonneg_right wide (by positivity)
    _ = T * (a * S^((2:ℝ)/7))^2 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hS]
      push_cast
      rw [show (2:ℝ)/7 * 2 = 4/7 by norm_num, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) low 2) ht

/-- Convert the lower length cutoff into the threshold for log ℓ. -/
theorem threshold (hS : 0 ≤ S) (ha : 0 ≤ a) (hα : 0 < α) (ht : 0 ≤ T)
    (hl : 0 < ℓ) (low : a * S^((2:ℝ)/7) ≤ ℓ)
    (large : 36 * Real.sqrt (2/α) ≤ T * a^((7:ℝ)/4)) :
    36 * Real.sqrt (2*S/α) * ℓ^((1:ℝ)/4) ≤ T * ℓ^2 := by
  have mid : 36 * Real.sqrt (2*S/α) ≤ T * ℓ^((7:ℝ)/4) := by
    calc
      _ = 36 * Real.sqrt (2/α) * Real.sqrt S := by
        rw [show 2*S/α = 2/α*S by ring, Real.sqrt_mul (by positivity), mul_assoc]
      _ ≤ T * a^((7:ℝ)/4) * Real.sqrt S :=
        mul_le_mul_of_nonneg_right large (Real.sqrt_nonneg _)
      _ = T * (a * S^((2:ℝ)/7))^((7:ℝ)/4) := by
        rw [Real.mul_rpow ha (by positivity), ← Real.rpow_mul hS,
          show (2:ℝ)/7 * (7/4) = 1/2 by norm_num, Real.sqrt_eq_rpow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        low (by norm_num)) ht
  refine (mul_le_mul_of_nonneg_right mid (by positivity : 0 ≤ ℓ^((1:ℝ)/4))).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hl, show (7:ℝ)/4 + 1/4 = 2 by norm_num, Real.rpow_two]

variable {G : Finset Order}

/-- Agreement to this one radius preserves all three places of
every split in G, and therefore all their tested contributions. -/
theorem records (hS : 0 ≤ S) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (low : a * S^((2:ℝ)/7) ≤ ℓ) (wide : b ≤ T * a^2)
    (high : ∀ e ∈ G, longest e ≤ b * S^((4:ℝ)/7))
    (same : ∀ j, length j ≤ T * ℓ^2 → x.val j = y.val j) :
    ∀ e ∈ G, x.val e.1 = y.val e.1 ∧ x.val e.2 = y.val e.2 ∧
      x.val (e.1-e.2) = y.val (e.1-e.2) ∧ c x e = c y e := by
  intro e he
  have all := (high e he).trans (contains hS ha ht low wide)
  have k := same _ ((le_max_left ..).trans all)
  have p := same _ (((le_max_right ..).trans (le_max_right ..)).trans all)
  have q := same _ (((le_max_left ..).trans (le_max_right ..)).trans all)
  refine ⟨k,p,q,?_⟩
  simp only [c, FourierProducts.incoming_eq, sub_sub_cancel, k, p, q]

variable {s H : ℝ} {g u : ℝ → State}

/-- The reference x misses H. A rival arc starts at the same date,
agrees to the specified radius, and attains H under the same force. -/
theorem price (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g s H x = none) (arc : Arc u (fun r => (g r).val) s H)
    (ha : 0 ≤ a) (hα : 0 < α) (ht : 1 ≤ T) (hl : 1 ≤ ℓ)
    (low : a * S^((2:ℝ)/7) ≤ ℓ) (large : 36 * Real.sqrt (2/α) ≤ T * a^((7:ℝ)/4))
    (cx : α * Z x ≤ 2*S) (cu : α * Z (u s) ≤ 2*S)
    (same : ∀ j, length j ≤ T * ℓ^2 → x.val j = (u s).val j) :
    Real.log ℓ ≤ ∫ r in s..H, wiener (u r).val ^ 2 := by
  have nonneg : 0 ≤ S := by linarith only [(mul_nonneg hα.le (Z_nn x)).trans cx]
  have rad : 1 ≤ T * ℓ^2 := one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ hl)
  have hp := zero_lt_one.trans_le hl
  exact SquareSafety.attainment_price hs cg miss arc rad ((le_div_iff₀' hα).mpr cx)
    ((le_div_iff₀' hα).mpr cu) same hp
    (threshold nonneg ha hα (zero_le_one.trans ht) hp low large)

end
end APulso.SquarePrice
